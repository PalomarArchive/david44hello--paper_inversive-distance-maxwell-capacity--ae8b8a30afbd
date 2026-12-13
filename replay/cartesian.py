"""Independent Cartesian formulas for the verification examples."""
# version 1.00 - Frozen Cartesian routines and deliberate errors for diagnostic checks.
import math
import time
import numpy as np
from scipy.special import roots_legendre

def dyadic_green_3d(obs, src, k, self_diag=None):
    """Independent clean-room 3D free-space dyadic Green tensor (I + k^-2 grad div) exp(ikR)/(4pi R)."""
    obs = np.asarray(obs, dtype=np.float64)
    src = np.asarray(src, dtype=np.float64)
    no, ns = obs.shape[0], src.shape[0]
    diff = obs[:, None, :] - src[None, :, :]  # (no, ns, 3)
    dist = np.sqrt(np.sum(diff * diff, axis=-1))
    if self_diag is not None:
        assert no == ns
        np.fill_diagonal(dist, 1.0)
    if np.any(dist <= 0.0):
        raise ValueError("Coincident source and observation coordinates")

    u = diff / dist[:, :, None]
    kr = k * dist
    g0 = np.exp(1j * kr) / (4.0 * np.pi * dist)
    c_eye = g0 * (1.0 + 1j / kr - 1.0 / (kr * kr))
    c_rr = g0 * (-1.0 - 3j / kr + 3.0 / (kr * kr))

    eye3 = np.eye(3, dtype=np.complex128)
    tensor = (
        c_eye[:, :, None, None] * eye3[None, None, :, :]
        + c_rr[:, :, None, None] * (u[:, :, :, None] * u[:, :, None, :])
    )
    if self_diag is not None:
        idx = np.arange(ns)
        tensor[idx, idx, :, :] = self_diag * eye3
    return tensor.transpose(0, 2, 1, 3).reshape(3 * no, 3 * ns)


def kkt_waterfill(svals, power):
    """Independent clean-room KKT water-filling capacity in nats (binary/exact prefix search)."""
    s = np.sort(np.asarray(svals, dtype=np.float64))[::-1]
    s = s[s > 1e-35]
    if s.size == 0 or power <= 0.0:
        return 0.0, 0
    inv_g = 1.0 / (s * s)
    cum = 0.0
    mu_opt = 0.0
    k_opt = 0
    for idx in range(s.size):
        cum += inv_g[idx]
        mu = (power + cum) / (idx + 1)
        if mu > inv_g[idx]:
            mu_opt = mu
            k_opt = idx + 1
        else:
            break
    if k_opt == 0:
        return 0.0, 0
    p_alloc = mu_opt - inv_g[:k_opt]
    assert abs(p_alloc.sum() - power) <= 1e-8 * max(1.0, power)
    cap = float(np.sum(np.log1p(p_alloc * (s[:k_opt] ** 2))))
    return cap, int(k_opt)


def make_sphere_quadrature(center_z, radius, n_theta, n_phi):
    """Gauss-Legendre in cos(theta) x uniform phi quadrature on sphere of radius R at (0,0,center_z)."""
    mu, w_mu = roots_legendre(n_theta)  # mu = cos(theta) in (-1, 1)
    sin_t = np.sqrt(np.maximum(0.0, 1.0 - mu * mu))
    phi = (2.0 * np.pi / n_phi) * np.arange(n_phi, dtype=np.float64)
    w_phi = 2.0 * np.pi / n_phi

    pts = []
    weights = []
    e_theta = []
    e_phi = []
    for i in range(n_theta):
        for j in range(n_phi):
            cp, sp = math.cos(phi[j]), math.sin(phi[j])
            ct, st = float(mu[i]), float(sin_t[i])
            pts.append([radius * st * cp, radius * st * sp, center_z + radius * ct])
            weights.append((radius ** 2) * float(w_mu[i]) * w_phi)
            e_theta.append([ct * cp, ct * sp, -st])
            e_phi.append([-sp, cp, 0.0])
    return (
        np.asarray(pts, dtype=np.float64),
        np.asarray(weights, dtype=np.float64),
        np.asarray(e_theta, dtype=np.float64),
        np.asarray(e_phi, dtype=np.float64),
    )


def project_tangential(mat, et_obs, ep_obs, et_src, ep_src):
    """Project 3*no x 3*ns Cartesian operator onto 2*no x 2*ns orthonormal tangential basis."""
    no = et_obs.shape[0]
    ns = et_src.shape[0]
    blocks = mat.reshape(no, 3, ns, 3)
    bo = np.stack([et_obs, ep_obs], axis=1)  # (no, 2, 3)
    bs = np.stack([et_src, ep_src], axis=1)  # (ns, 2, 3)
    proj = np.einsum("oac,ocsd,sbd->oasb", bo, blocks, bs)
    return proj.reshape(2 * no, 2 * ns)


def sample_ellipsoid_voxels(semi_axes, center_z, rot_deg, n_axis):
    """Independent Cartesian voxel discretization of a rotated triaxial ellipsoid."""
    ax, ay, az = semi_axes
    rmax = max(ax, ay, az)
    step = (2.0 * rmax) / n_axis
    coords = -rmax + (np.arange(n_axis) + 0.5) * step
    gx, gy, gz = np.meshgrid(coords, coords, coords, indexing="ij")
    x = gx.ravel()
    y = gy.ravel()
    z = gz.ravel()
    th = math.radians(rot_deg)
    c, s = math.cos(th), math.sin(th)
    xl = c * x + s * y
    yl = -s * x + c * y
    mask = (xl / ax) ** 2 + (yl / ay) ** 2 + (z / az) ** 2 <= 1.0
    pts = np.column_stack([x[mask], y[mask], z[mask] + center_z])
    dv = step ** 3
    return pts, dv


def module2_anisotropic_ellipsoid_curvature():
    """Module 2: Independent non-axisymmetric rotated triaxial ellipsoid test of det(K_A + K_B)."""
    t0 = time.time()
    k = 3.0
    gap = 0.25
    n_axis = 8
    axes_a = (0.80, 1.30, 1.00)  # kappa_x = 1/0.64 = 1.5625, kappa_y = 1/1.69 = 0.591716
    axes_b = (1.20, 0.75, 1.00)  # kappa_x = 1/1.44 = 0.694444, kappa_y = 1/0.5625 = 1.777778
    za = -axes_a[2] - gap / 2.0
    zb = +axes_b[2] + gap / 2.0

    pts_a, dv_a = sample_ellipsoid_voxels(axes_a, za, 0.0, n_axis)
    ka_mat = np.diag([axes_a[2] / (axes_a[0] ** 2), axes_a[2] / (axes_a[1] ** 2)])
    kb_mat = np.diag([axes_b[2] / (axes_b[0] ** 2), axes_b[2] / (axes_b[1] ** 2)])

    rows = []
    for deg in (0.0, 37.0, 90.0):
        pts_b, dv_b = sample_ellipsoid_voxels(axes_b, zb, deg, n_axis)
        th = math.radians(deg)
        rot = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
        h_mat = ka_mat + rot @ kb_mat @ rot.T
        sqrt_det_h = float(math.sqrt(np.linalg.det(h_mat)))
        g_ba = dyadic_green_3d(pts_b, pts_a, k) * math.sqrt(dv_a * dv_b)
        sv = np.linalg.svd(g_ba, compute_uv=False)
        rows.append({
            "rot_deg": deg,
            "n_vox_a": int(len(pts_a)),
            "n_vox_b": int(len(pts_b)),
            "sqrt_det_H": sqrt_det_h,
            "inv_sqrt_det_H": 1.0 / sqrt_det_h,
            "cap_1e12": kkt_waterfill(sv, 1e12)[0],
            "cap_1e24": kkt_waterfill(sv, 1e24)[0],
            "count_gt_1e-6": int(np.sum(sv > 1e-6)),
            "top6": [float(v) for v in sv[:6]],
        })
    out = {
        "k": k,
        "gap": gap,
        "axes_a": axes_a,
        "axes_b": axes_b,
        "rows": rows,
        "aligned_90_beats_crossed_0_at_1e24": bool(rows[2]["cap_1e24"] > rows[0]["cap_1e24"]),
        "elapsed_s": round(time.time() - t0, 2),
    }
    return out


def ball_voxels(center_z, radius, n_axis):
    """Cartesian voxel grid inside unit ball."""
    step = (2.0 * radius) / n_axis
    c = -radius + (np.arange(n_axis) + 0.5) * step
    gx, gy, gz = np.meshgrid(c, c, c, indexing="ij")
    x, y, z = gx.ravel(), gy.ravel(), gz.ravel()
    mask = x * x + y * y + z * z <= radius * radius
    pts = np.column_stack([x[mask], y[mask], z[mask] + center_z])
    return pts, step ** 3


def module3_passive_relay_cleanroom():
    """Module 3: Clean-room 3-ball passive relay check (local dielectric, plasmonic, nonlocal mirror)."""
    t0 = time.time()
    k = 3.0
    gap = 0.25
    spacing = 2.0 + gap  # 2.25
    results = []
    for n_axis in (4, 6):
        pts_a, dv = ball_voxels(-spacing, 1.0, n_axis)
        pts_c, _ = ball_voxels(0.0, 1.0, n_axis)
        pts_b, _ = ball_voxels(+spacing, 1.0, n_axis)
        nv = len(pts_c)
        dim = 3 * nv

        s_off = dv * dyadic_green_3d(pts_c, pts_c, k, self_diag=0.0)
        self_term = -1.0 / (3.0 * k * k) + 1j * (dv * k / (6.0 * np.pi))
        s_mat = s_off + self_term * np.eye(dim, dtype=np.complex128)
        min_im_s = float(np.linalg.eigvalsh(s_mat.imag)[0])
        assert min_im_s > -1e-9, f"Radiation positivity failed: {min_im_s}"

        g_ba = dv * dyadic_green_3d(pts_b, pts_a, k)
        g_ca = dv * dyadic_green_3d(pts_c, pts_a, k)
        g_bc = dv * dyadic_green_3d(pts_b, pts_c, k)

        perm = np.zeros((dim, dim), dtype=np.float64)
        for i in range(nv):
            target = np.array([pts_c[i, 0], pts_c[i, 1], -pts_c[i, 2]])
            dists = np.linalg.norm(pts_c - target[None, :], axis=1)
            j = int(np.argmin(dists))
            assert dists[j] < 1e-10
            perm[3 * i:3 * i + 3, 3 * j:3 * j + 3] = np.eye(3)
        assert np.array_equal(perm, perm.T)

        eye_d = np.eye(dim, dtype=np.complex128)
        chi_invs = {
            "local_dielectric_12": (1.0 / (k * k * (12.0 + 0.1j - 1.0))) * eye_d,
            "local_plasmonic_m2": (1.0 / (k * k * (-2.0 + 0.2j - 1.0))) * eye_d,
            "nonlocal_mirror": (0.02 - 0.04j) * eye_d + 0.2 * perm,
        }

        s_vac = np.linalg.svd(g_ba, compute_uv=False)
        row = {
            "n_axis": n_axis,
            "n_vox": int(nv),
            "dim": int(dim),
            "min_eig_Im_S": min_im_s,
            "vacuum_caps": {str(p): kkt_waterfill(s_vac, p)[0] for p in (1e4, 1e12, 1e24, 1e40)},
            "responses": {},
        }
        for name, chi_inv in chi_invs.items():
            recip_chi = float(np.linalg.norm(chi_inv - chi_inv.T))
            assert recip_chi < 1e-14
            chi_mat = np.linalg.inv(chi_inv)
            min_im_chi = float(np.linalg.eigvalsh(chi_mat.imag)[0])
            assert min_im_chi > 0.0, f"Non-passive chi for {name}: {min_im_chi}"

            sys_mat = chi_inv - s_mat
            j_ind = np.linalg.solve(sys_mat, g_ca)
            res = float(np.linalg.norm(sys_mat @ j_ind - g_ca) / np.linalg.norm(g_ca))
            assert res < 1e-11
            scat = g_bc @ j_ind
            tot = g_ba + scat
            s_tot = np.linalg.svd(tot, compute_uv=False)
            s_scat = np.linalg.svd(scat, compute_uv=False)
            row["responses"][name] = {
                "min_eig_Im_chi": min_im_chi,
                "ls_residual": res,
                "full_caps": {str(p): kkt_waterfill(s_tot, p)[0] for p in (1e4, 1e12, 1e24, 1e40)},
                "scat_caps": {str(p): kkt_waterfill(s_scat, p)[0] for p in (1e4, 1e12, 1e24, 1e40)},
            }
        results.append(row)
    return {"k": k, "gap": gap, "results": results, "elapsed_s": round(time.time() - t0, 2)}


def module5_multirelay_gravity_and_cd_seed():
    """Module 5: MULTI_RELAY Schur + 5-path + Lax-Milgram, GRAVITY_BOUND 1/(l+3) + slack, & CD seed rescore."""
    t0 = time.time()
    rng = np.random.default_rng(20261213)

    k = 2.5
    p_a = np.array([[-0.2, 0.0, -4.0], [0.2, 0.1, -4.0], [0.0, -0.2, -3.8]])
    p_1 = np.array([[-0.2, 0.1, -1.3], [0.2, -0.1, -1.2], [0.0, 0.2, -1.4]])
    p_2 = np.array([[-0.1, -0.2, +1.3], [0.2, 0.2, +1.2], [0.0, -0.1, +1.4]])
    p_b = np.array([[-0.2, 0.0, +4.0], [0.2, -0.1, +4.0], [0.0, 0.2, +3.9]])
    self_rad = 1j * k / (6.0 * np.pi)

    g_ba = dyadic_green_3d(p_b, p_a, k)
    g_1a = dyadic_green_3d(p_1, p_a, k)
    g_2a = dyadic_green_3d(p_2, p_a, k)
    g_b1 = dyadic_green_3d(p_b, p_1, k)
    g_b2 = dyadic_green_3d(p_b, p_2, k)
    g_12 = dyadic_green_3d(p_1, p_2, k)
    g_21 = dyadic_green_3d(p_2, p_1, k)
    g_11 = dyadic_green_3d(p_1, p_1, k, self_diag=self_rad)
    g_22 = dyadic_green_3d(p_2, p_2, k, self_diag=self_rad)

    def rand_passive_sym(n, eta=0.3):
        a_r = rng.normal(size=(n, n))
        a_r = 0.5 * (a_r + a_r.T)
        b_i = rng.normal(size=(n, n))
        b_i = b_i @ b_i.T + eta * np.eye(n)
        return a_r + 1j * b_i

    chi1 = rand_passive_sym(9, eta=0.25)
    chi2 = rand_passive_sym(9, eta=0.25)
    chi1_inv = np.linalg.inv(chi1)
    chi2_inv = np.linalg.inv(chi2)

    g_rr = np.block([[g_11, g_12], [g_21, g_22]])
    chi_r_inv = np.block([[chi1_inv, np.zeros((9, 9))], [np.zeros((9, 9)), chi2_inv]])
    m_sys = chi_r_inv - g_rr
    g_ra = np.vstack([g_1a, g_2a])
    g_br = np.hstack([g_b1, g_b2])
    f_ba_direct = g_ba + g_br @ np.linalg.solve(m_sys, g_ra)

    t1_bare = np.linalg.inv(chi1_inv - g_11)
    f_ba_1 = g_ba + g_b1 @ t1_bare @ g_1a
    f_b2_1 = g_b2 + g_b1 @ t1_bare @ g_12
    f_2a_1 = g_2a + g_21 @ t1_bare @ g_1a
    f_22_1 = g_22 + g_21 @ t1_bare @ g_12
    t2_dressed = np.linalg.inv(chi2_inv - f_22_1)
    f_ba_schur = f_ba_1 + f_b2_1 @ t2_dressed @ f_2a_1
    schur_err = float(np.linalg.norm(f_ba_direct - f_ba_schur) / np.linalg.norm(f_ba_direct))
    assert schur_err < 1e-13

    t2_bare = np.linalg.inv(chi2_inv - g_22)
    f_11_2 = g_11 + g_12 @ t2_bare @ g_21
    t1_dressed = np.linalg.inv(chi1_inv - f_11_2)
    f_ba_5paths = (
        g_ba
        + g_b1 @ t1_dressed @ g_1a
        + g_b2 @ t2_dressed @ g_2a
        + g_b1 @ t1_dressed @ g_12 @ t2_bare @ g_2a
        + g_b2 @ t2_dressed @ g_21 @ t1_bare @ g_1a
    )
    path5_err = float(np.linalg.norm(f_ba_direct - f_ba_5paths) / np.linalg.norm(f_ba_direct))
    assert path5_err < 1e-13

    min_im_f22 = float(np.linalg.eigvalsh(f_22_1.imag)[0])
    assert min_im_f22 > 0.0
    M_max = max(float(np.linalg.norm(chi1, 2)), float(np.linalg.norm(chi2, 2)))
    eta_min = min(float(np.linalg.eigvalsh(chi1.imag)[0]), float(np.linalg.eigvalsh(chi2.imag)[0]))
    inv_norm_obs = float(np.linalg.norm(np.linalg.inv(m_sys), 2))
    lm_bound = (M_max ** 2) / eta_min
    assert inv_norm_obs <= lm_bound + 1e-12

    r_q, w_r = roots_legendre(32)
    r_q = 0.5 * (r_q + 1.0)
    w_r = 0.5 * w_r
    vol_shell_errs = []
    for l in range(9):
        val = float(np.sum(w_r * (r_q ** (l + 2))))
        vol_shell_errs.append(abs(val - 1.0 / (l + 3.0)))
    max_grav_ratio_err = max(vol_shell_errs)
    assert max_grav_ratio_err < 1e-14

    idx = np.arange(48, dtype=np.float64)
    z_fib = 1.0 - (2.0 * idx + 1.0) / 48.0
    ang = idx * math.pi * (3.0 - math.sqrt(5.0))
    rad = np.sqrt(1.0 - z_fib * z_fib)
    unit_fib = np.column_stack([rad * np.cos(ang), rad * np.sin(ang), z_fib])
    p_src = unit_fib[list(range(8))] + np.array([0.0, 0.0, -2.25])
    p_obs = unit_fib[list(range(40, 48))] + np.array([0.0, 0.0, +2.25])
    p_rel = unit_fib[[0, 1, 2, 3, 44, 45, 46, 47]]
    kc = 3.0
    s_cd = dyadic_green_3d(p_rel, p_rel, kc, self_diag=1j * kc / (6.0 * math.pi))
    d_cd = dyadic_green_3d(p_obs, p_src, kc)
    j_cd = np.linalg.solve(-1j * 0.04 * np.eye(24) - s_cd, dyadic_green_3d(p_rel, p_src, kc))
    tot_cd = d_cd + dyadic_green_3d(p_obs, p_rel, kc) @ j_cd
    cd_score, _ = kkt_waterfill(np.linalg.svd(tot_cd, compute_uv=False), 1000.0)
    cd_vac, _ = kkt_waterfill(np.linalg.svd(d_cd, compute_uv=False), 1000.0)
    cd_score_err = abs(cd_score - 6.739024118957865)
    cd_vac_err = abs(cd_vac - 6.610129724219760)
    assert cd_score_err < 1e-12 and cd_vac_err < 1e-12

    return {
        "multirelay_schur_rel_err": schur_err,
        "multirelay_5path_rel_err": path5_err,
        "multirelay_min_eig_Im_F22": min_im_f22,
        "lax_milgram_obs_norm": inv_norm_obs,
        "lax_milgram_theory_bound": lm_bound,
        "gravity_1_over_l_plus_3_max_err": max_grav_ratio_err,
        "cd_seed_cleanroom_score": cd_score,
        "cd_seed_cleanroom_vacuum": cd_vac,
        "cd_seed_score_diff_vs_task": cd_score_err,
        "cd_seed_vac_diff_vs_task": cd_vac_err,
        "elapsed_s": round(time.time() - t0, 2),
    }


def module6_adversarial_negative_controls():
    """Module 6: Deliberate bug injections verifying all physical/algebraic guards trigger loudly."""
    k = 3.0
    pts_c, dv = ball_voxels(0.0, 1.0, 4)
    nv = len(pts_c)
    dim = 3 * nv
    s_off = dv * dyadic_green_3d(pts_c, pts_c, k, self_diag=0.0)

    s_bad = s_off + (-1.0 / (3.0 * k * k) - 1j * (dv * k / (6.0 * np.pi))) * np.eye(dim)
    bad_rad_min_eig = float(np.linalg.eigvalsh(s_bad.imag)[0])
    assert bad_rad_min_eig < -1e-3

    chi_active = np.linalg.inv((0.02 + 0.04j) * np.eye(dim))
    active_min_eig = float(np.linalg.eigvalsh(chi_active.imag)[0])
    assert active_min_eig < -1e-2

    pts_a, _ = ball_voxels(-2.25, 1.0, 4)
    pts_b, _ = ball_voxels(+2.25, 1.0, 4)
    g_ba = dv * dyadic_green_3d(pts_b, pts_a, k)
    g_ab = dv * dyadic_green_3d(pts_a, pts_b, k)
    g_ca = dv * dyadic_green_3d(pts_c, pts_a, k)
    g_cb = dv * dyadic_green_3d(pts_c, pts_b, k)
    g_bc = dv * dyadic_green_3d(pts_b, pts_c, k)
    g_ac = dv * dyadic_green_3d(pts_a, pts_c, k)
    s_good = s_off + (-1.0 / (3.0 * k * k) + 1j * (dv * k / (6.0 * np.pi))) * np.eye(dim)
    gyro = np.zeros((dim, dim), dtype=np.complex128)
    for i in range(nv):
        gyro[3 * i, 3 * i + 1] = 0.15j
        gyro[3 * i + 1, 3 * i] = -0.15j
    chi_nr_inv = (0.02 - 0.04j) * np.eye(dim) + gyro
    k_ba_nr = g_ba + g_bc @ np.linalg.solve(chi_nr_inv - s_good, g_ca)
    k_ab_nr = g_ab + g_ac @ np.linalg.solve(chi_nr_inv - s_good, g_cb)
    nr_asym = float(np.linalg.norm(k_ba_nr - k_ab_nr.T) / np.linalg.norm(k_ba_nr))
    assert nr_asym > 1e-4

    a, b, d = 1.0, 0.7, 2.5
    p_wrong = d - 0.5 * b
    c1_w = -p_wrong / (p_wrong ** 2 - a * a)
    c2_w = -(d - p_wrong) / (b * b - (d - p_wrong) ** 2)
    kelvin_wrong_gap = abs(c1_w - c2_w)
    assert kelvin_wrong_gap > 0.1

    return {
        "ctrl1_wrong_rad_sign_min_eig_ImS": bad_rad_min_eig,
        "ctrl2_active_relay_min_eig_ImChi": active_min_eig,
        "ctrl3_nonreciprocal_asymmetry": nr_asym,
        "ctrl4_wrong_kelvin_pole_center_gap": kelvin_wrong_gap,
        "all_4_negative_controls_triggered": True,
    }

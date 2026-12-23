/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Waves.ApertureDefs

/-! Operators on families of modes: Hilbert-Schmidt sums, their approximation by finitely many modes, the generating function of the
squared amplitudes, and families of waves `phi(t) e^{imα}` on strips. -/

@[expose] public section

open MeasureTheory Set Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate Nat ENNReal

namespace MaxwellCapacity.ModeOps

/-! ### Hilbert-Schmidt sums -/

theorem sum_norm_sq_le (c : HarmSeq) (s : Finset (ℤ × ℕ)) : ∑ p ∈ s, ‖c p‖ ^ 2 ≤ ‖c‖ ^ 2 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) c
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2, Real.rpow_two] at h
  exact sum_le_hasSum s (fun _ _ => by positivity) h

/-- Cauchy's inequality for a square summable sequence and a family with bounded square sums. -/
theorem sum_mul_le (c : HarmSeq) (a : ℤ × ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (K : ℝ) (s : Finset (ℤ × ℕ)) (hK : ∑ p ∈ s, a p ^ 2 ≤ K) :
    ∑ p ∈ s, ‖c p‖ * a p ≤ ‖c‖ * √K := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun p => ‖c p‖) a).trans ?_
  refine mul_le_mul ?_ (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _) (norm_nonneg _)
  exact (Real.sqrt_le_sqrt (sum_norm_sq_le c s)).trans_eq (Real.sqrt_sq (norm_nonneg c))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem exists_hs (g : ℤ × ℕ → F) (K : ℝ) (hK : ∀ s : Finset (ℤ × ℕ), ∑ p ∈ s, ‖g p‖ ^ 2 ≤ K) :
    ∃ A : HarmSeq →L[ℂ] F, (∀ c, HasSum (fun p => c p • g p) (A c)) ∧ ‖A‖ ≤ √K := by
  have hb : ∀ (c : HarmSeq) (s : Finset (ℤ × ℕ)), ∑ p ∈ s, ‖c p • g p‖ ≤ √K * ‖c‖ := by
    intro c s
    simp only [norm_smul]
    rw [mul_comm]
    exact sum_mul_le c (fun p => ‖g p‖) (fun p => norm_nonneg _) K s (hK s)
  have hn : ∀ c : HarmSeq, Summable fun p => ‖c p • g p‖ := fun c => summable_of_sum_le (fun _ => norm_nonneg _) (hb c)
  have hs : ∀ c : HarmSeq, Summable fun p => c p • g p := fun c => (hn c).of_norm
  obtain ⟨L, hL⟩ : ∃ L : HarmSeq →ₗ[ℂ] F, ∀ c, L c = ∑' p, c p • g p := by
    refine ⟨{ toFun := fun c => ∑' p, c p • g p, map_add' := fun x y => ?_, map_smul' := fun z x => ?_ }, fun c => rfl⟩
    · rw [← (hs x).tsum_add (hs y)]
      refine tsum_congr fun p => ?_
      rw [lp.coeFn_add, Pi.add_apply, add_smul]
    · rw [RingHom.id_apply, ← (hs x).tsum_const_smul]
      refine tsum_congr fun p => ?_
      rw [lp.coeFn_smul, Pi.smul_apply, smul_assoc]
  have hbound : ∀ c, ‖L c‖ ≤ √K * ‖c‖ := fun c => by
    rw [hL]
    exact (norm_tsum_le_tsum_norm (hn c)).trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (hb c))
  refine ⟨L.mkContinuous (√K) hbound, fun c => ?_, LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg K) _⟩
  rw [LinearMap.mkContinuous_apply, hL]
  exact (hs c).hasSum

/-- Leaving out finitely many modes. -/
theorem snum_le_tail {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] (g : ℤ × ℕ → G) (K₀ : ℝ) (s₀ : Finset (ℤ × ℕ)) (hK₀ : ∀ s : Finset (ℤ × ℕ), Disjoint s s₀ → ∑ p ∈ s, ‖g p‖ ^ 2 ≤ K₀)
    (A : HarmSeq →L[ℂ] G) (hA : ∀ c, HasSum (fun p => c p • g p) (A c)) : snum A s₀.card ≤ √K₀ := by
  classical
  obtain ⟨A₁, hA₁, hn⟩ := exists_hs (fun p => if p ∈ s₀ then 0 else g p) K₀ (fun s => by
    have h1 : ∑ p ∈ s, ‖(if p ∈ s₀ then 0 else g p)‖ ^ 2 = ∑ p ∈ s.filter (fun p => p ∉ s₀), ‖g p‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ s₀ <;> simp [hp]
    rw [h1]
    exact hK₀ _ (Finset.disjoint_left.2 fun p hp => (Finset.mem_filter.1 hp).2))
  have hR : ∀ c, (A - A₁) c = ∑ p ∈ s₀, c p • g p := by
    intro c
    have h1 := (hA c).sub (hA₁ c)
    have h2 : HasSum (fun p => if p ∈ s₀ then c p • g p else 0) (∑ p ∈ s₀, (if p ∈ s₀ then c p • g p else 0)) :=
      hasSum_sum_of_ne_finset_zero fun p hp => by simp [hp]
    have h3 : (fun p => c p • g p - c p • (if p ∈ s₀ then 0 else g p)) = fun p => if p ∈ s₀ then c p • g p else 0 := by
      funext p
      by_cases hp : p ∈ s₀ <;> simp [hp]
    rw [h3] at h1
    rw [ContinuousLinearMap.sub_apply, h1.unique h2]
    exact Finset.sum_congr rfl fun p hp => by simp [hp]
  have hrank : LinearMap.rank ((A - A₁ : HarmSeq →L[ℂ] G) : HarmSeq →ₗ[ℂ] G) ≤ (s₀.card : Cardinal) := by
    have h1 : LinearMap.range ((A - A₁ : HarmSeq →L[ℂ] G) : HarmSeq →ₗ[ℂ] G) ≤ Submodule.span ℂ ((s₀.image g : Finset G) : Set G) := by
      rintro y ⟨c, rfl⟩
      change (A - A₁) c ∈ _
      rw [hR]
      refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem g hp)
    refine (Submodule.rank_mono h1).trans ((rank_span_finset_le _).trans ?_)
    exact_mod_cast Finset.card_image_le
  have h := snum_le_of_rank A (A - A₁) s₀.card hrank
  rw [sub_sub_cancel] at h
  exact h.trans hn

/-- The image of a unit sequence. -/
theorem hs_unit (g : ℤ × ℕ → F) (A : HarmSeq →L[ℂ] F) (hA : ∀ c, HasSum (fun p => c p • g p) (A c)) (m : ℤ) (i : ℕ) :
    A (harmUnit m i) = g (m, i) := by
  classical
  refine (hA (harmUnit m i)).unique ?_
  have h1 : (fun p => (harmUnit m i) p • g p) = fun p => if p = (m, i) then g (m, i) else 0 := by
    funext p
    unfold harmUnit
    rw [lp.single_apply]
    by_cases hp : p = (m, i)
    · subst hp
      simp
    · simp [hp, Pi.single_apply]
  rw [h1]
  exact hasSum_ite_eq _ _

/-! ### The generating function of the squared amplitudes -/

/-- `i! (i + 2|m|)!`. -/
noncomputable def wt (p : ℤ × ℕ) : ℝ := (p.2 ! : ℝ) * ((p.2 + 2 * p.1.natAbs)! : ℝ)

theorem wt_pos (p : ℤ × ℕ) : 0 < wt p := by
  unfold wt
  exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

/-- `x^{2l} / (i! (i + 2|m|)!)`. -/
noncomputable def sq (x : ℝ) (p : ℤ × ℕ) : ℝ := x ^ (2 * deg p.1 p.2) / wt p

theorem sq_nonneg' (x : ℝ) (p : ℤ × ℕ) : 0 ≤ sq x p := div_nonneg (by rw [pow_mul]; positivity) (wt_pos p).le

private noncomputable def pairTerm (x : ℝ) (q : ℕ × ℕ) : ℝ := x ^ q.1 / (q.1 ! : ℝ) * (x ^ q.2 / (q.2 ! : ℝ))

private theorem sum_pairTerm_le {x : ℝ} (hx : 0 ≤ x) (t : Finset (ℕ × ℕ)) : ∑ q ∈ t, pairTerm x q ≤ Real.exp x * Real.exp x := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ q ∈ t, q.1 < N ∧ q.2 < N := by
    refine ⟨t.sup (fun q => q.1 + q.2) + 1, fun q hq => ?_⟩
    have := Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hq
    omega
  have h1 : t ⊆ Finset.range N ×ˢ Finset.range N := fun q hq => by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact hN q hq
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun q _ _ => by unfold pairTerm; positivity).trans ?_
  rw [Finset.sum_product]
  change ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, x ^ a / (a ! : ℝ) * (x ^ b / (b ! : ℝ)) ≤ _
  rw [← Finset.sum_mul_sum]
  exact mul_le_mul (Real.sum_le_exp_of_nonneg hx N) (Real.sum_le_exp_of_nonneg hx N) (Finset.sum_nonneg fun i _ => by positivity)
    (Real.exp_pos x).le

private theorem sq_eq_pairTerm (x : ℝ) (p : ℤ × ℕ) : sq x p = pairTerm x (p.2, p.2 + 2 * p.1.natAbs) := by
  unfold sq pairTerm wt deg
  rw [show 2 * (p.2 + p.1.natAbs) = p.2 + (p.2 + 2 * p.1.natAbs) by ring, pow_add]
  field_simp

private theorem sum_sq_half {x : ℝ} (hx : 0 ≤ x) (s : Finset (ℤ × ℕ)) (h : (∀ p ∈ s, 0 ≤ p.1) ∨ ∀ p ∈ s, p.1 < 0) :
    ∑ p ∈ s, sq x p ≤ Real.exp x * Real.exp x := by
  classical
  have hinj : Set.InjOn (fun p : ℤ × ℕ => (p.2, p.2 + 2 * p.1.natAbs)) (s : Set (ℤ × ℕ)) := by
    rintro ⟨m, i⟩ hp ⟨m', i'⟩ hp' heq
    have h1 : i = i' := congrArg Prod.fst heq
    have h2 : i + 2 * m.natAbs = i' + 2 * m'.natAbs := congrArg Prod.snd heq
    rcases h with h | h
    · have h3 : 0 ≤ m := h _ hp
      have h4 : 0 ≤ m' := h _ hp'
      refine Prod.ext ?_ h1
      change m = m'
      omega
    · have h3 : m < 0 := h _ hp
      have h4 : m' < 0 := h _ hp'
      refine Prod.ext ?_ h1
      change m = m'
      omega
  refine le_trans (le_of_eq ?_) (sum_pairTerm_le hx (s.image fun p : ℤ × ℕ => (p.2, p.2 + 2 * p.1.natAbs)))
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ => sq_eq_pairTerm x p

/-- The squared amplitudes sum up to an exponential. -/
theorem sum_sq_le {x : ℝ} (hx : 0 ≤ x) (s : Finset (ℤ × ℕ)) : ∑ p ∈ s, sq x p ≤ 2 * Real.exp (2 * x) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun p => 0 ≤ p.1)]
  have h1 := sum_sq_half hx (s.filter fun p => 0 ≤ p.1) (Or.inl fun p hp => (Finset.mem_filter.1 hp).2)
  have h2 := sum_sq_half hx (s.filter fun p => ¬0 ≤ p.1) (Or.inr fun p hp => not_le.1 (Finset.mem_filter.1 hp).2)
  have h3 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  rw [h3]
  linarith

/-- The modes of large degree. -/
theorem sum_sq_tail_le {x : ℝ} (hx : 0 < x) (N : ℕ) (s : Finset (ℤ × ℕ)) (hs : ∀ p ∈ s, N ≤ deg p.1 p.2) :
    ∑ p ∈ s, sq x p ≤ 2 * (Real.exp x * ((x * Real.exp 1) ^ N / (N ! : ℝ))) ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = max x (N : ℝ) := ⟨_, rfl⟩
  have hxy : x ≤ y := by rw [hy]; exact le_max_left _ _
  have hNy : (N : ℝ) ≤ y := by rw [hy]; exact le_max_right _ _
  have hy0 : 0 < y := hx.trans_le hxy
  have hyx : y ≤ x + N := by
    rw [hy]
    exact max_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by linarith)
  have hq0 : 0 ≤ x / y := by positivity
  have hq1 : x / y ≤ 1 := (div_le_one hy0).2 hxy
  have h1 : ∀ p ∈ s, sq x p ≤ (x / y) ^ (2 * N) * sq y p := by
    intro p hp
    have h2 : sq x p = (x / y) ^ (2 * deg p.1 p.2) * sq y p := by
      unfold sq
      rw [div_pow]
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 (by have := hs p hp; omega)) (sq_nonneg' y p)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_sq_le hy0.le s) (by positivity)).trans ?_
  have hf : (0 : ℝ) < (N ! : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h3 : (N ! : ℝ) ≤ y ^ N := by
    calc (N ! : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ y ^ N := pow_le_pow_left₀ (Nat.cast_nonneg N) hNy N
  have h4 : Real.exp y ≤ Real.exp x * Real.exp 1 ^ N := by
    rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
    exact Real.exp_le_exp.2 hyx
  have h5 : (x / y) ^ N * Real.exp y ≤ Real.exp x * ((x * Real.exp 1) ^ N / (N ! : ℝ)) := by
    rw [div_pow, mul_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hy0 N) hf]
    calc x ^ N * Real.exp y * (N ! : ℝ) ≤ x ^ N * (Real.exp x * Real.exp 1 ^ N) * y ^ N := by gcongr
      _ = Real.exp x * (x ^ N * Real.exp 1 ^ N) * y ^ N := by ring
  have h6 : (x / y) ^ (2 * N) * (2 * Real.exp (2 * y)) = 2 * ((x / y) ^ N * Real.exp y) ^ 2 := by
    rw [two_mul y, Real.exp_add]
    ring
  rw [h6]
  gcongr

/-! ### Waves on a strip -/

/-- The product measure on `S × (0, 2π]`. -/
noncomputable def strip (S : Set ℝ) : Measure (ℝ × ℝ) := (volume.restrict S).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

/-- The wave `phi(t) e^{imα}`. -/
noncomputable def wave (phi : ℝ → ℝ) (m : ℤ) (q : ℝ × ℝ) : ℂ := (phi q.1 : ℂ) * cexp (I * m * q.2)

private theorem norm_phase (m : ℤ) (α : ℝ) : ‖cexp (I * m * α)‖ = 1 := by
  have h : I * (m : ℂ) * (α : ℂ) = ((m * α : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem norm_wave (phi : ℝ → ℝ) (m : ℤ) (q : ℝ × ℝ) : ‖wave phi m q‖ = |phi q.1| := by
  rw [wave, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem integral_angle (n : ℤ) :
    ∫ α in Ioc (0 : ℝ) (2 * Real.pi), cexp (I * n * α) = if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with hn
  · subst hn
    simp
  · have hc : I * (n : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hn)
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (I * n * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    rw [h1]
    simp

variable {S : Set ℝ}

theorem memLp_wave {phi : ℝ → ℝ} (hφ : Measurable phi) (hi : IntegrableOn (fun t => phi t ^ 2) S) (m : ℤ) : MemLp (wave phi m) 2 (strip S) := by
  have h0 : MemLp phi 2 (volume.restrict S) := (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2 hi
  have h1 : MemLp (fun q : ℝ × ℝ => phi q.1) 2 (strip S) := h0.comp_fst _
  refine h1.of_le ?_ (Eventually.of_forall fun q => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold wave
    fun_prop
  · rw [norm_wave, Real.norm_eq_abs]

theorem inner_wave {phi ψ : ℝ → ℝ} (hφ : Measurable phi) (hψ : Measurable ψ) (hi : IntegrableOn (fun t => phi t ^ 2) S)
    (hj : IntegrableOn (fun t => ψ t ^ 2) S) (m m' : ℤ) :
    ⟪(memLp_wave hφ hi m).toLp _, (memLp_wave hψ hj m').toLp _⟫_ℂ =
      if m = m' then ((2 * Real.pi * ∫ t in S, phi t * ψ t : ℝ) : ℂ) else 0 := by
  rw [L2.inner_def]
  have h1 : ∫ q, ⟪(memLp_wave hφ hi m).toLp _ q, (memLp_wave hψ hj m').toLp _ q⟫_ℂ ∂(strip S) =
      ∫ q : ℝ × ℝ, ((phi q.1 * ψ q.1 : ℝ) : ℂ) * cexp (I * ((m' - m : ℤ) : ℂ) * q.2) ∂(strip S) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_wave hφ hi m).coeFn_toLp, (memLp_wave hψ hj m').coeFn_toLp] with q h1 h2
    rw [h1, h2, wave, wave]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_intCast]
    have h3 : cexp (I * ((m' - m : ℤ) : ℂ) * q.2) = cexp (I * m' * q.2) * cexp (-I * m * q.2) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h3]
    push_cast
    ring
  rw [h1, strip, integral_prod_mul (fun t : ℝ => ((phi t * ψ t : ℝ) : ℂ)) (fun α : ℝ => cexp (I * ((m' - m : ℤ) : ℂ) * α)),
    integral_angle, integral_complex_ofReal]
  by_cases h : m = m'
  · subst h
    simp only [sub_self, if_true]
    push_cast
    ring
  · have h6 : m' - m ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    simp only [h, h6, if_false, mul_zero]

/-- A family of waves with bounded square sums. -/
theorem exists_wave_family (hS : MeasurableSet S) (phi : ℤ × ℕ → ℝ → ℝ) (hφ : ∀ p, Measurable (phi p)) (b : ℝ → ℝ) (hb : IntegrableOn b S)
    (h : ∀ t ∈ S, ∀ s : Finset (ℤ × ℕ), ∑ p ∈ s, phi p t ^ 2 ≤ b t) :
    ∃ (hi : ∀ p, IntegrableOn (fun t => phi p t ^ 2) S) (A : HarmSeq →L[ℂ] Lp ℂ 2 (strip S)),
      (∀ c, HasSum (fun p => c p • (memLp_wave (hφ p) (hi p) p.1).toLp _) (A c)) ∧
      ∀ (s₀ : Finset (ℤ × ℕ)) (b₀ : ℝ → ℝ), IntegrableOn b₀ S →
        (∀ t ∈ S, ∀ s : Finset (ℤ × ℕ), Disjoint s s₀ → ∑ p ∈ s, phi p t ^ 2 ≤ b₀ t) → snum A s₀.card ≤ √(2 * Real.pi * ∫ t in S, b₀ t) := by
  have hi : ∀ p, IntegrableOn (fun t => phi p t ^ 2) S := by
    intro p
    refine Integrable.mono' hb ((hφ p).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    have h1 := h t ht {p}
    rw [Finset.sum_singleton] at h1
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm : ∀ p, ‖(memLp_wave (hφ p) (hi p) p.1).toLp _‖ ^ 2 = 2 * Real.pi * ∫ t in S, phi p t ^ 2 := by
    intro p
    have h1 := inner_wave (hφ p) (hφ p) (hi p) (hi p) p.1 p.1
    rw [inner_self_eq_norm_sq_to_K, if_pos rfl] at h1
    have h2 : ((‖(memLp_wave (hφ p) (hi p) p.1).toLp _‖ ^ 2 : ℝ) : ℂ) = ((2 * Real.pi * ∫ t in S, phi p t * phi p t : ℝ) : ℂ) := by
      rw [← h1]
      push_cast
      rfl
    rw [Complex.ofReal_inj] at h2
    rw [h2]
    simp only [pow_two]
  have hsum : ∀ (s : Finset (ℤ × ℕ)) (b₀ : ℝ → ℝ), IntegrableOn b₀ S → (∀ t ∈ S, ∑ p ∈ s, phi p t ^ 2 ≤ b₀ t) →
      ∑ p ∈ s, ‖(memLp_wave (hφ p) (hi p) p.1).toLp _‖ ^ 2 ≤ 2 * Real.pi * ∫ t in S, b₀ t := by
    intro s b₀ hb₀ hs
    simp only [hnorm]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun p _ => hi p]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_mono_on (integrable_finsetSum _ fun p _ => hi p) hb₀ hS hs
  obtain ⟨A, hA, -⟩ := exists_hs (fun p => (memLp_wave (hφ p) (hi p) p.1).toLp _) (2 * Real.pi * ∫ t in S, b t)
    fun s => hsum s b hb fun t ht => h t ht s
  exact ⟨hi, A, hA, fun s₀ b₀ hb₀ hs₀ => snum_le_tail _ _ s₀ (fun s hs => hsum s b₀ hb₀ fun t ht => hs₀ t ht s hs) A hA⟩

/-- The operator of a family of waves, as a pointwise sum. -/
theorem wave_family_coe (hS : MeasurableSet S) (phi : ℤ × ℕ → ℝ → ℝ) (hφ : ∀ p, Measurable (phi p)) (b : ℝ → ℝ)
    (h : ∀ t ∈ S, ∀ s : Finset (ℤ × ℕ), ∑ p ∈ s, phi p t ^ 2 ≤ b t) (hi : ∀ p, IntegrableOn (fun t => phi p t ^ 2) S)
    (A : HarmSeq →L[ℂ] Lp ℂ 2 (strip S)) (hA : ∀ c, HasSum (fun p => c p • (memLp_wave (hφ p) (hi p) p.1).toLp _) (A c)) (c : HarmSeq) :
    A c =ᵐ[strip S] fun q => ∑' p, c p * wave (phi p) p.1 q := by
  classical
  have h1 := tendstoInMeasure_of_tendsto_Lp (hA c)
  obtain ⟨ns, hns, hae⟩ := h1.exists_seq_tendsto_ae'
  have h2 : ∀ s : Finset (ℤ × ℕ), (∑ p ∈ s, c p • (memLp_wave (hφ p) (hi p) p.1).toLp _ : Lp ℂ 2 (strip S)) =ᵐ[strip S]
      fun q => ∑ p ∈ s, c p * wave (phi p) p.1 q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
    | insert p s hp ih =>
      rw [Finset.sum_insert hp]
      filter_upwards [Lp.coeFn_add (c p • (memLp_wave (hφ p) (hi p) p.1).toLp _) (∑ p ∈ s, c p • (memLp_wave (hφ p) (hi p) p.1).toLp _),
        ih, Lp.coeFn_smul (c p) ((memLp_wave (hφ p) (hi p) p.1).toLp _), (memLp_wave (hφ p) (hi p) p.1).coeFn_toLp] with q e1 e2 e3 e4
      rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, e4, Finset.sum_insert hp, smul_eq_mul]
  have hSae : ∀ᵐ q ∂(strip S), q.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS)
  filter_upwards [hae, ae_all_iff.2 h2, hSae] with q h3 h4 h5
  have h6 : Summable fun p => c p * wave (phi p) p.1 q := by
    refine Summable.of_norm (summable_of_sum_le (c := ‖c‖ * √(b q.1)) (fun _ => norm_nonneg _) fun s => ?_)
    simp only [norm_mul, norm_wave]
    refine sum_mul_le c (fun p => |phi p q.1|) (fun p => abs_nonneg _) _ s ?_
    simp only [sq_abs]
    exact h q.1 h5 s
  refine tendsto_nhds_unique h3 ?_
  refine (h6.hasSum.comp hns).congr fun n => ?_
  exact (h4 (ns n)).symm

end MaxwellCapacity.ModeOps

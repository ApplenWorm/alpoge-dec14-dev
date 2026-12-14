import P.M52569
import P.M23711

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w463224
open Matrix w581521.L w581521.w397618 w581521.v169275 w581521.w243304.Q w581521.v169275.w509195
open w581521.w234091.v747052 (w418333 w096662)
open w581521.w234091 (w277309 w608540 w125699 w917721 w587449 w014140 w966720)
open w581521.w933418 (v921748 w940399 Eqv v083616 v159054 w524132)
variable {D : w063846} {p d n i : ℕ} {v : v921748 p} {V : ValuationSubring ℂ} {𝔱 : w508236 D.n}

theorem w110703 (hp : p.Prime) (v : v921748 p) {z : ℤ} (k : ℕ) : ∀ x : ℚ, p ^ k * x = z → (x : ℂ) ∈ v.V → ∃ y : ℤ, x = y := by
  induction k with
  | zero => exact fun x h _ => ⟨z, by simpa using h⟩
  | succ k j =>
    intro x h m
    obtain ⟨y, e⟩ := j (p * x) (by rw [← h]; ring) (by push_cast; exact mul_mem (natCast_mem _ p) m)
    by_cases c : (p : ℤ) ∣ y
    · obtain ⟨y, rfl⟩ := c
      exact ⟨y, mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (by exact_mod_cast e)⟩
    have a := w458324 (v := v) hp ((Nat.Prime.coprime_iff_not_dvd hp).2 (mt Int.natCast_dvd.2 c)).symm
    have b : (y.natAbs : ℂ) = p * (y.sign * x) := by
      rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, ← Rat.cast_intCast y, ← e]; push_cast; ring
    rw [b, map_mul] at a
    exact (a.not_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 (mul_mem (intCast_mem _ _) m)))).elim
def w024272 (V : ValuationSubring ℂ) (n : ℕ) : Subring (w427199 n ℚ) := (w704916 V n).comap (Rat.castHom ℂ).mapMatrix
theorem w044465 (A : w427199 n ℤ) : w277309 A ∈ w024272 V n := w731417 A
theorem w603763 {c : ℚ} {X : w427199 n ℚ} (h : (c : ℂ) ∈ V) (k : X ∈ w024272 V n) : c • X ∈ w024272 V n := w599955.2 fun a b =>
  (Rat.cast_mul c (X a b)).symm.subst (motive := (· ∈ V)) (mul_mem h (w599955.1 k a b))
theorem w891789 (hp : p.Prime) (c : d.Coprime p) (k : ℕ) : ((k / d : ℚ) : ℂ) ∈ v.V := (v.V.valuation_le_one_iff _).1 (by
  push_cast; rw [map_div₀, w458324 hp c, div_one]; exact (v.V.valuation_le_one_iff _).2 (natCast_mem _ k))
theorem w868153 (hp : p.Prime) (v : v921748 p) (w042049 : Nat.Coprime 3 p) {u w : ℕ → w427199 n ℤ} {α α' θ θ' β : w427199 n ℚ} {A₁ A₂ T₁ T₂ B : w427199 n ℤ}
    (l : w502244 u w α β) (w144888 : w966720 u) (w364621 : w966720 w) (w850106 : w217210 3 (w 3) 1) (u1 : ∀ M : ℕ, M.Coprime p → w217210 M (u M) 1)
    (w136914 : ∀ N, 0 < N → ∃ U, w217210 N (u N * U) 1) (a₁ : w277309 A₁ = ((p ^ i : ℕ) : ℚ) • α) (a₂ : w277309 A₂ = ((p ^ i : ℕ) : ℚ) • α') (w141433 : α * α' = 1)
    (t₁ : w277309 T₁ = (d : ℚ) • θ) (t₂ : w277309 T₂ = (d : ℚ) • θ') (c : d.Coprime p)
    (b : (d : ℚ) • (θ - w277309 (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • w277309 B) (η : Eqv p 3 (α * (θ * α' * θ')) 1) :
    ∃ G, w277309 G = β * (θ * α' * θ') ∧ w217210 3 G 1 := by
  obtain ⟨d₀, A₀, B₀, d0, a₀, b₀, l⟩ := l
  obtain ⟨e, d₁, c₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0.ne' p hp.ne_one
  replace c₁ := ((Nat.Prime.coprime_iff_not_dvd hp).2 c₁).symm
  have w106151 : ∀ {k : ℕ}, k.Coprime p → 0 < k := fun h => Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one (by simpa using h))
  have z₁ : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (w106151 c₁).ne'
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (w106151 c).ne'
  have zp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have k : ∀ N, 0 < N → ∃ W, w277309 (w N) * α = β * w277309 (u N) + ((N : ℚ) / (p ^ e * d₁)) • w277309 W := fun N h => (w736449 (l N h)).imp fun W t => by
    rw [w418333, w418333, show w277309 A₀ = _ from a₀, show w277309 B₀ = _ from b₀, mul_smul_comm, smul_mul_assoc, ← smul_sub] at t
    rw [div_eq_inv_mul, mul_smul, ← t, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity), add_sub_cancel]
  have w128421 : β = ((p : ℚ) ^ e * d₁)⁻¹ • w277309 B₀ := by rw [show w277309 B₀ = _ from b₀, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity)]
  have h1 : Eqv p 3 (β * (θ * α' * θ')) 1 := by
    have cN := (w042049.mul_left c₁).mul_left (c.pow_left 2)
    obtain ⟨W, t⟩ := k _ (w106151 cN)
    obtain ⟨W', t'⟩ := w736449 (u1 _ cN)
    refine w104452 (w136838 ⟨e + i, (B₀ * W' + W) * (T₁ * A₂ * T₂), ?_⟩) (w104452 (w039007 (w248248 (w (3 * d₁ * d ^ 2))) η)
      (by rw [mul_one, ← w086039]; exact w418969 ((w340245 w364621 (w106151 cN) ⟨d₁ * d ^ 2, by ring⟩).1 w850106)))
    rw [← mul_assoc _ α, ← sub_mul, t, sub_eq_iff_eq_add.1 t', w086039, show w933418.w277309 _ = (w277309 (B₀ * W') + w277309 W) * w277309 (T₁ * A₂ * T₂) from
      (w418333 _ _).trans (congrArg (· * _) ((Int.castRingHom ℚ).mapMatrix.map_add _ _)), w418333, w418333, w418333, t₁, t₂, a₂, mul_add β,
      mul_one, add_right_comm, add_sub_cancel_right, w128421]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, smul_add, smul_smul]
    congr 2 <;> (push_cast; field_simp; ring)
  have h2 : β * (θ * α' * θ') ∈ w024272 v.V n := by
    have w314287 := pow_pos hp.pos (e + (2 * i + 1))
    obtain ⟨W, t⟩ := k _ w314287
    obtain ⟨U, s⟩ := w136914 _ w314287
    obtain ⟨W₂, s⟩ := w736449 s
    obtain ⟨W₃, r⟩ := w736449 (w144888 _ _ w314287 (pow_dvd_pow p (Nat.le_add_left (2 * i + 1) e)))
    set U₀ := w277309 (u (p ^ (e + (2 * i + 1))))
    set w₀ := w (p ^ (e + (2 * i + 1)))
    replace t : β * U₀ = w277309 w₀ * α - (((p ^ (2 * i + 1) : ℕ) : ℚ) / d₁) • w277309 W := by
      rw [t, eq_sub_iff_add_eq]; congr 2; push_cast; field_simp; ring
    have q : ((p ^ i : ℕ) : ℚ) • β = (w277309 w₀ * w277309 A₁ - (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • w277309 W) * w277309 U -
        (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • (w277309 B₀ * w277309 W₂) := by
      rw [w418333, w086039, sub_eq_iff_comm] at s
      rw [← mul_one β, ← s, mul_sub, ← mul_assoc, t, a₁, show w277309 B₀ = _ from b₀]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub, smul_smul]
      congr 2; congr 1
      all_goals (push_cast; field_simp; ring)
    have y : θ = U₀ + (p ^ (2 * i + 1) : ℚ) • ((((1 : ℕ) : ℚ) / d) • w277309 B + w277309 W₃) := by
      rw [smul_add, smul_comm, ← b, ← Nat.cast_pow, ← r, smul_smul, Nat.cast_one, one_div_mul_cancel z, one_smul]; abel
    have : β * (θ * α' * θ') = (w277309 w₀ - (((p ^ (i + 1) : ℕ) : ℚ) / d₁) • (w277309 W * w277309 A₂) + (((p : ℕ) : ℚ) / (1 : ℕ)) •
        (((p ^ i : ℕ) : ℚ) • β * ((((1 : ℕ) : ℚ) / d) • w277309 B + w277309 W₃) * w277309 A₂)) * ((((1 : ℕ) : ℚ) / d) • w277309 T₂) := by
      generalize (((1 : ℕ) : ℚ) / d) • w277309 B + w277309 W₃ = X at y
      rw [t₂, smul_smul _ (d : ℚ), Nat.cast_one, one_div_mul_cancel z, one_smul, ← mul_assoc, ← mul_assoc, y, mul_add, t, add_mul, sub_mul,
        mul_assoc _ α, w141433, mul_one, a₂]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 3; congr 1
      all_goals (push_cast; field_simp; ring)
    rw [this, q]
    exact mul_mem (add_mem (sub_mem (w044465 _) (w603763 (w891789 hp c₁ _) (mul_mem (w044465 _) (w044465 _)))) (w603763 (w891789 hp (Nat.coprime_one_left p) _)
      (mul_mem (mul_mem (sub_mem (mul_mem (sub_mem (mul_mem (w044465 _) (w044465 _)) (w603763 (w891789 hp c₁ _) (w044465 _))) (w044465 _)) (w603763 (w891789 hp c₁ _)
        (mul_mem (w044465 _) (w044465 _)))) (add_mem (w603763 (w891789 hp c _) (w044465 _)) (w044465 _))) (w044465 _)))) (w603763 (w891789 hp c _) (w044465 _))
  obtain ⟨j, Z, t⟩ := id h1
  choose G hG using fun a b => w110703 hp v (z := 3 * Z a b) j _ ((congrFun₂ t a b).trans (by simp)) (w599955.1 ((w024272 v.V n).sub_mem h2 (one_mem _)) a b)
  have : w277309 (of G + 1) = β * (θ * α' * θ') := ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans
    (eq_sub_iff_add_eq.1 (Matrix.ext fun a b => (hG a b).symm.trans (by rw [map_one])))
  exact ⟨_, this, w666457 w042049 (by rwa [this, w086039])⟩
theorem w402042 {G : w427199 D.n ℤ} (h : D.Hom D (w277309 G)) (c : w217210 3 G 1) : D.v463352 D (w277309 G) := ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2
  (Ne.isUnit fun z => by
    have := congrArg det (w014140.1 c)
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_one, det_one,
      Int.cast_eq_zero.1 ((Int.cast_det G).trans z), map_zero] at this
    exact absurd this (by decide)))).trans (Fintype.card_fin _), rfl, h⟩
theorem w787066 (fn : w365847) (hp : p.Prime) {C : D.v410370} {σ c u δ} (n : C.w180751 σ c c u) (h : D.Hom D δ) (f : v159054 δ c = c)
    (u1 : ∀ M : ℕ, M.Coprime p → w217210 M (u M) 1) : w502244 u u δ δ := by
  obtain ⟨β, -, ⟨d, A, B, d0, a, -, l⟩, -⟩ := fn D D C C σ δ c c c u u h n (f.symm ▸ n : C.w180751 σ (v159054 δ c) c u)
  obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun i j => by
    have c := u1 (p * ((A - B) i j).natAbs + 1) (by simp)
    have := w917721 (w587449 (w125699 c) w608540) (w917721 (l _ (Nat.succ_pos _)) (w587449 w608540 c))
    rw [Matrix.one_mul, Matrix.mul_one] at this
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (this i j) (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos)))
  exact ⟨d, A, A, d0, a, a, l⟩
theorem w991548 (t1 : w700457) {C : D.v410370} {σ c u} (b : w524132 D c 𝔱) (n : C.w180751 σ c c u) : ∀ a ∈ 𝔱, w234091.w528174 u a a := fun a m => by
  have e : w684624 (fun i => (((∏ i, (a i).den : ℕ) : ℚ) * a i).num) = ((∏ i, (a i).den : ℕ) : ℚ) • a := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (v745907 (by simp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  refine ⟨_, _, _, Finset.prod_pos fun i _ => (a i).pos, e, e, fun N h i => t1 D C σ c u n _ ?_ N i h⟩
  rw [e]
  refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ w729349 _ = 0) ?_ (by simp [w611040])
    (fun _ _ _ _ s t => by rw [w512220, add_mulVec, s, t, add_zero]) (fun _ _ _ s => by rw [w758509, smul_mulVec, s, smul_zero]) b.1.2.2
  rintro _ ⟨x, r, rfl⟩
  have : ad D.L ℝ (w729349 x) = (ad D.L ℚ x).map (Rat.castHom ℝ) := by ext; simp [ad, w729349, Matrix.sum_apply]
  exact funext fun j => (this ▸ ((Rat.castHom ℝ).map_mulVec _ _ j).symm :
    _ = Rat.castHom ℝ _).trans (by rw [(b.2.1 x).1 r _ (𝔱.smul_mem _ m)]; simp)
theorem w124237 {θ : w427199 D.n ℚ} (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) {x} (m : x ∈ v015092 𝔱) : v083616 θ *ᵥ x = x :=
  (Submodule.span_le (p := LinearMap.eqLocus (v083616 θ).mulVecLin .id)).2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun j => by simpa [v337716, w729349, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (h a r) j)) m
theorem w770778 {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (w295602 n ℂ)) (a : ∀ i j, IsAlgebraic ℚ (e i j)) : ∃ N : ι → Fin n → ℂ,
    (∀ i b, IsAlgebraic ℚ (N i b)) ∧ ∀ (Δ : w427199 n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  let M : w427199 n w340002 := of fun b j => ⟨e (ε.symm j) b, mem_algebraicClosure_iff.2 (a _ _)⟩
  have u := (isUnit_iff_isUnit_det ((algebraMap w340002 ℂ).mapMatrix M)).1 (linearIndependent_cols_iff_isUnit.1
    (e.linearIndependent.comp _ ε.symm.injective))
  rw [← RingHom.map_det] at u
  refine ⟨fun i b => M⁻¹ (ε i) b, fun i b => mem_algebraicClosure_iff.1 (M⁻¹ (ε i) b).2, fun Δ a b => ?_⟩
  conv_lhs => rw [← mul_one Δ, ← map_one (algebraMap w340002 ℂ).mapMatrix, ← mul_nonsing_inv M (Ne.isUnit fun z => u.ne_zero
    (by rw [z, map_zero])), map_mul, ← mul_assoc, mul_apply, ← ε.sum_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun j => (Δ *ᵥ e j) a * _) (ε.symm_apply_apply i)
theorem w769001 {A : w427199 n ℂ} {x : w295602 n ℂ} (h : ∀ a b, V.valuation (A a b) < 1) (k : ∀ a, x a ∈ V) (a) : V.valuation ((A *ᵥ x) a) < 1 :=
  V.valuation.map_sum_lt (s := .univ) (f := fun b => A a b * x b) one_ne_zero fun b _ => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_lt_of_le (h a b) ((V.valuation_le_one_iff _).2 (k b)))
theorem w991774 {A P : w427199 n ℂ} {l : Fin n → ℂ} {ω : ℂ} (u : P.det ≠ 0) (e : A * P = P * diagonal l)
    (h : ∀ b c, V.valuation (A b c - if b = c then ω else 0) < 1) (j) : V.valuation (l j - ω) < 1 := by
  obtain ⟨b, -, m⟩ := Finset.univ.exists_max_image (fun b => V.valuation (P b j)) ⟨j, Finset.mem_univ _⟩
  have z : P b j ≠ 0 := fun z => u (det_eq_zero_of_column_eq_zero j fun a => by simpa [z] using m a (Finset.mem_univ _))
  have := w769001 (A := of fun b c => A b c - if b = c then ω else 0) (x := fun a => P a j / P b j) h (fun a =>
    (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (m a (Finset.mem_univ _)) zero_le)) b
  have e := congrFun₂ e b j
  rw [mul_diagonal, mul_apply] at e
  convert this using 2
  simp [mulVec, dotProduct, sub_mul, ← mul_div_assoc, sub_div, ← Finset.sum_div, e, z]
variable (ρ : w816339 D 𝔱)
theorem w132972 (k) : ad D.L ℂ (Complex.I • v337716 D.y₀) *ᵥ ρ.e k = (if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [ρ.w088828, w963047, sum_mulVec]
  simp only [ρ.wt, ← Finset.sum_smul]
  split_ifs with h
  · obtain ⟨j, h⟩ := h; simp [← h]
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun z => h ⟨j, z⟩]
theorem w127315 (k) : D.w046811 D.y₀ *ᵥ ρ.e k = (-Complex.I * if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [mul_smul, ← w132972, w758509, smul_mulVec, smul_smul]; simp [w063846.w046811]
theorem v324100 {k : Fin ρ.r × Fin 3} (h : k.1 ∉ Set.range ρ.J) : w564480 D (ρ.e k) := fun y m => by
  obtain ⟨Ω, c, s⟩ := w298454 (e := ρ.e) ρ.wt fun σ => if σ = k.1 then 1 else 0
  have q : Ω * Ω = Ω := w231635 ρ.e fun j => by rw [← mulVec_mulVec, s, mulVec_smul, s]; split_ifs <;> simp
  have w144888 : ∀ y ∈ D.X, D.w046811 y ^ 3 = -D.w046811 y := fun y m => w178239 (connectedComponentIn_subset _ _ m)
  have z : ∀ y ∈ D.X, (1 + Ω * D.w046811 y ^ 2) * (Ω * D.w046811 y) = 0 := fun y m => by
    rw [add_mul, one_mul, mul_assoc, ← mul_assoc _ Ω, ← ((show Commute Ω (D.w046811 y) from c _).pow_right 2).eq, mul_assoc, ← pow_succ, w144888 y m,
      ← mul_assoc, q, mul_neg, add_neg_cancel]
  have w140793 : ∀ y ∈ D.X, (1 + Ω * D.w046811 y ^ 2) * (1 + Ω * D.w046811 y ^ 2) = 1 + Ω * D.w046811 y ^ 2 := fun y m => by
    rw [mul_add, mul_one, add_eq_left]; nth_rw 2 [pow_two]; rw [← mul_assoc Ω, ← mul_assoc, z y m, zero_mul]
  let f : w295602 D.n ℝ → ℂ := fun y => (1 + Ω * D.w046811 y ^ 2).det
  have : det _ = det _ := isPreconnected_connectedComponentIn.constant_of_mapsTo (f := f)
    (Set.toFinite ({0, 1} : Set ℂ)).isDiscrete (Continuous.continuousOn (by unfold f w063846.w046811 ad v337716; fun_prop)) (fun y m =>
      IsIdempotentElem.iff_eq_zero_or_one.1 ((det_mul _ _).symm.trans (congrArg det (w140793 y m)))) m
    (mem_connectedComponentIn D.mem)
  have z₀ : Ω * D.w046811 D.y₀ = 0 := w231635 ρ.e fun j => by
    rw [← mulVec_mulVec, w127315, mulVec_smul, s, zero_mulVec]
    by_cases t : j.1 = k.1
    · rw [t, if_neg h, mul_zero, zero_smul]
    · rw [if_neg t, zero_smul, smul_zero]
  rw [pow_two (D.w046811 D.y₀), ← mul_assoc, z₀, zero_mul, add_zero, det_one] at this
  have := ((isUnit_iff_isUnit_det _).2 (this ▸ isUnit_one)).mul_right_eq_zero.1 (z y m)
  rw [← one_smul ℂ (ρ.e k), ← if_pos (t := (1 : ℂ)) (e := 0) (rfl : k.1 = k.1), ← s, mulVec_mulVec, w063846.w046811, ← c]
  exact (congrArg (· *ᵥ _) this).trans (zero_mulVec _)
theorem w446746 {g g' : w427199 D.n ℂ} (a : w954675 D.L g) (e : g * g' = 1) {σ} {l l' : ℂ} (h : g *ᵥ ρ.e (σ, 0) = l • ρ.e (σ, 0))
    (h' : g *ᵥ ρ.e (σ, 2) = l' • ρ.e (σ, 2)) : l * l' = 1 := by
  have z : ρ.e (σ, 0) ⬝ᵥ w825663 D.L ℂ *ᵥ ρ.e (σ, 2) ≠ 0 := fun z => ρ.e.ne_zero (σ, 0) ((nondegenerate_of_det_ne_zero
    (w084195 (R := ℂ) D.mem)).eq_zero_of_ortho fun w => (toLinearMap₂'_apply' _ _ w).symm.trans (LinearMap.congr_fun (ρ.e.ext
      (f₂ := 0) fun ⟨τ, t⟩ => by
      have := w519622 (L := D.L) (ρ.e (σ, 1)) (ρ.e (σ, 0)) (ρ.e (τ, t))
      rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
      rw [toLinearMap₂'_apply']
      refine this.elim (fun q => ?_) id
      obtain rfl | r := eq_or_ne σ τ
      · fin_cases t
        · norm_num at q
        · norm_num at q
        · exact z
      · simp [r] at q) w))
  have := congrArg (fun K => ρ.e (σ, 0) ⬝ᵥ K *ᵥ ρ.e (σ, 2)) (a.w825663 e)
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec _ gᵀ, vecMul_transpose, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact (mul_eq_right₀ z).1 this
theorem fin {U g g' : w427199 D.n ℂ} {l : Fin ρ.r → ℂ} {ω : ℂ} (ev : ∀ k a, ρ.e k a ∈ V) (c : ∀ a b, V.valuation ((U - g) a b) < 1)
    (a : w954675 D.L g) (e : g * g' = 1) (f : ∀ σ, g *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1)) (h : ∀ σ, g *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0))
    (w : ∀ j, V.valuation (l (ρ.J j) - ω) < 1) (w247127 : V.valuation ω = 1)
    (o : ∀ x, (∀ a, x a ∈ V) → w564480 D x → ∀ a, V.valuation (((1 - U) *ᵥ x) a) < 1) (k b) :
    V.valuation (((U - (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.v132842 D.y₀)) *ᵥ ρ.e k) b) < 1 := by
  have q : ∀ t : ℂ, D.w046811 D.y₀ *ᵥ ρ.e k = (-Complex.I * t) • ρ.e k → (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.v132842 D.y₀) *ᵥ ρ.e k =
      (1 + (ω - 1) * (t ^ 2 + t) / 2 + (ω⁻¹ - 1) * (t ^ 2 - t) / 2) • ρ.e k := fun t s => by
    simp only [w063846.pm, w063846.v132842, add_mulVec, sub_mulVec, smul_mulVec, neg_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, s, mulVec_smul]
    match_scalars
    linear_combination (-((ω - 1) * (t ^ 2 + t) + (ω⁻¹ - 1) * (t ^ 2 - t)) / 2) * Complex.I_mul_I
  rw [sub_mulVec, q _ (w127315 ρ k)]
  split_ifs with r
  · obtain ⟨l', s⟩ := w257273 (e := ρ.e) ρ.wt a f k
    rw [← sub_add_sub_cancel _ (g *ᵥ ρ.e k), ← sub_mulVec, s, ← sub_smul]
    refine V.valuation.map_add_lt (w769001 c (ev k) b) ((map_mul _ _ _).trans_lt
      (mul_lt_one_of_lt_of_le ?_ ((V.valuation_le_one_iff _).2 (ev k b))))
    obtain ⟨_, t⟩ := k
    obtain ⟨j, rfl⟩ := r
    have y := fun t => smul_left_injective ℂ (ρ.e.ne_zero (ρ.J j, t))
    fin_cases t
    · convert w j using 2
      rw [y _ (s.symm.trans (h _))]; simp; ring
    · rw [y _ (s.symm.trans ((f _).trans (one_smul ℂ _).symm))]; simp
    · have z := (V.valuation.map_eq_of_sub_lt (w247127 ▸ w j)).trans w247127
      have z' := V.valuation.ne_zero_iff.1 (z ▸ one_ne_zero)
      have w855427 := V.valuation.ne_zero_iff.1 (w247127 ▸ one_ne_zero)
      convert (show V.valuation (-(l (ρ.J j) - ω) / (l (ρ.J j) * ω)) < 1 by
        rw [map_div₀, map_mul, z, w247127, Valuation.map_neg, mul_one, div_one]; exact w j) using 2
      rw [eq_inv_of_mul_eq_one_right (w446746 ρ a e (h _) s)]; norm_num; field_simp
  · have := o _ (ev k) (v324100 ρ r) b
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Valuation.map_sub_swap] at this
    simpa using this

end w581521.w243304.w463224

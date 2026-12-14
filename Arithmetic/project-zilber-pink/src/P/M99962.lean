import Mathlib
import P.M61624
import P.M04725

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open L (w954675)

section w757402
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K]

theorem w857792 (hk : (w825663 L K).det ≠ 0) {M : w427199 n K} (hM : ∀ x y, M *ᵥ (ad L K x *ᵥ y) = 0) : M = 0 := by
  let D : Submodule K (w295602 n K) := Submodule.span K (Set.range fun p : w295602 n K × w295602 n K => ad L K p.1 *ᵥ p.2)
  have hD : D = ⊤ := by
    by_contra w713276
    obtain ⟨f, w029106, w162464⟩ := D.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 w713276)
    let w : w295602 n K := fun i => f (Pi.single i 1)
    have hfw : ∀ v, f v = w ⬝ᵥ v := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk)
    let a : w295602 n K := (w825663 L K)⁻¹ *ᵥ w
    have hka : w825663 L K *ᵥ a = w := by
      simp only [a]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hk), one_mulVec]
    have haf : ∀ v, a ⬝ᵥ w825663 L K *ᵥ v = f v := fun v => by
      rw [w581521.L.w198395, hfw, dotProduct_comm, hka]
    have w118788 : ∀ x y, a ⬝ᵥ w825663 L K *ᵥ (ad L K x *ᵥ y) = 0 := fun x y => by
      rw [haf]; exact w162464 (Submodule.subset_span ⟨(x, y), rfl⟩)
    have hxa : ∀ x, ad L K x *ᵥ a = 0 := fun x => by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := w581521.L.w519622 (L := L) x a (Pi.single i 1)
      rw [w118788, neg_zero, w581521.L.w198395] at this
      simpa [single_dotProduct] using this
    have w476970 : ad L K a = 0 := w397612 fun y => by rw [w581521.L.w605519, hxa, neg_zero, zero_mulVec]
    have ha0 : a = 0 := by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := w581521.L.w891079 (L := L) (Pi.single i 1) a
      rw [w476970, mul_zero, trace_zero, single_dotProduct, one_mul] at this
      simpa using this
    apply w029106
    refine LinearMap.ext fun v => ?_
    rw [← haf, ha0, zero_dotProduct]; rfl
  have hle : D ≤ LinearMap.ker M.mulVecLin := Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
    rw [← hp]; simp [hM]
  apply w397612
  intro y
  have : y ∈ LinearMap.ker M.mulVecLin := hle (hD ▸ Submodule.mem_top)
  simpa using this

theorem w032353 (hk : (w825663 L K).det ≠ 0) {z z' : w427199 n K} (hz : z ∈ w481399 L K) (hz' : z' ∈ w481399 L K) :
    z * z' = z' * z := by
  have w100591 : ∀ x, z * ad L K x = ad L K x * z := hz
  have w379563 : ∀ x, z' * ad L K x = ad L K x * z' := hz'
  have : z * z' - z' * z = 0 := w857792 hk fun x y => by
    have e1 : z' *ᵥ (ad L K x *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ y := by rw [mulVec_mulVec, ← w601580 hz']
    have e2 : z *ᵥ (ad L K (z' *ᵥ x) *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by
      rw [mulVec_mulVec, w100591, ← mulVec_mulVec]
    have w694113 : z *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, w100591, ← mulVec_mulVec]
    have w033666 : z' *ᵥ (ad L K x *ᵥ (z *ᵥ y)) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, ← w601580 hz']
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e1, e2, w694113, w033666, sub_self]
  exact sub_eq_zero.1 this

theorem w062668 {h y : w295602 n K} {i : ℤ} : y ∈ wt L (-h) i ↔ y ∈ wt L h (-i) := by
  rw [w250258, w250258, w581521.L.w846479, neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul]; push_cast; rfl

theorem w055779 {c : ℕ} {h : w295602 n K} (hz : w873665 L c h) : w873665 L c (-h) := by
  unfold w873665 at *
  refine eq_top_iff.2 (hz ▸ iSup₂_le fun i hi y hy => ?_)
  have hi' : -i ∈ Set.Icc (-c : ℤ) c := ⟨by linarith [hi.2], by linarith [hi.1]⟩
  exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (-h) j) (-i) hi') (w062668.2 (by simpa using hy))

variable [CharZero K]
theorem w054565 {N P : w427199 n K} (hN : IsNilpotent N) (h : N * P = 0) : IsNilpotent.exp N * P = P := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : w427199 n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem w642917 {N P : w427199 n K} (hN : IsNilpotent N) (h : P * N = 0) : P * IsNilpotent.exp N = P := by
  unfold IsNilpotent.exp
  rw [Finset.mul_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : w427199 n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem w746555 {A p : w427199 n K} (hp : p ∈ Algebra.adjoin ℚ {A}) (S : Submodule K (w295602 n K))
    (hS : ∀ z ∈ S, A *ᵥ z ∈ S) : ∀ z ∈ S, p *ᵥ z ∈ S := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact hS
  | algebraMap r =>
    intro z hz; rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact S.smul_of_tower_mem r hz
  | add x y _ _ hx hy => intro z hz; rw [add_mulVec]; exact S.add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy => intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

end w757402

section w656313
variable {R : Type} [Ring R]
theorem w487117 {g g' e : R} (h1 : g * g' = 1) (h4 : e * g' = g' * e) (h5 : e * e = e) :
    (g * e + (1 - e)) * (g' * e + (1 - e)) = 1 := by
  linear_combination (norm := noncomm_ring) g * h4 * e + h1 * e * e + h5 + h5 - g * h5 - g' * h5 - h4 * e
theorem w918923 {g g' e A : R} (h1 : g' * g = 1) (h2 : e * A = A * e) (h3 : e * g = g * e) (h4 : e * g' = g' * e)
    (h5 : e * e = e) : (g * e + (1 - e)) * A = (g * e * A * g' + (1 - e) * A) * (g * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) g * h2 - g * e * A * h1 * e - g * h2 * e - g * A * h5 - g * e * A * h4 +
    g * A * h5 * g' - g * h2 * (1 - e) * g' + A * g * h5 + A * h3 * e + h2 * g * e - A * h5 - h2 * e
theorem w468241 {g e z : R} (w931373 : z * g = g * z) (w629826 : z * e = e * z) :
    z * (g * e + (1 - e)) = (g * e + (1 - e)) * z := by
  linear_combination (norm := noncomm_ring) w931373 * e + g * w629826 - w629826
end w656313

section w497388
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

theorem w472838 {y : w295602 n ℚ_[l]} : y ∈ LinearMap.range d.e.mulVecLin ↔ d.e *ᵥ y = y := by
  constructor
  · rintro ⟨z, rfl⟩; simp only [Matrix.mulVecLin_apply]; rw [mulVec_mulVec, d.ty.1.w319400.1]
  · intro h; exact ⟨y, by simpa using h⟩

theorem w785282 : Lie.Sub L (LinearMap.range d.e.mulVecLin) := fun x hx y hy => by
  rw [w472838] at hx hy ⊢
  show d.e *ᵥ (ad L ℚ_[l] x *ᵥ y) = ad L ℚ_[l] x *ᵥ y
  rw [mulVec_mulVec, ← (d.ty.1.w319400.2.2 x hx).1, ← mulVec_mulVec, hy]

theorem w601765 : ∀ a ∈ LinearMap.range d.e.mulVecLin,
    (∀ y ∈ LinearMap.range d.e.mulVecLin, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := fun a ha h => by
  rw [w472838] at ha
  refine (d.ty.1.w319400.2.2 a ha).2 (w397612 fun z => ?_)
  rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩

theorem w577978 {y : w295602 n ℚ_[l]} (hy : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by
  rw [← hy, mulVec_mulVec, d.cut.2.2.1]

theorem w052020 {y : w295602 n ℚ_[l]} (hy : d.e *ᵥ y = y) :
    ad L ℚ_[l] y * (1 - d.e₁) = 0 ∧ (1 - d.e₁) * ad L ℚ_[l] y = 0 := by
  have h1 : ad L ℚ_[l] y = d.e₁ * ad L ℚ_[l] y := by
    conv_lhs => rw [← w577978 d hy]
    exact w601580 d.cut.1 y
  have hc : d.e₁ * ad L ℚ_[l] y = ad L ℚ_[l] y * d.e₁ := d.cut.1 y
  exact ⟨by rw [mul_sub, mul_one, ← hc, ← h1, sub_self], by rw [sub_mul, one_mul, ← h1, sub_self]⟩

theorem w370815 {y : w295602 n ℚ_[l]} {g : w872068 n l} (hy : d.e *ᵥ y = y) (hg : w213904 L y g) :
    g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁ := by
  rw [hg.2]; exact ⟨w054565 hg.1 (w052020 d hy).1, w642917 hg.1 (w052020 d hy).2⟩

theorem w792422 (s : List (w872068 n l))
    (hs : ∀ g ∈ s, g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁) :
    s.prod.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * s.prod.1 = 1 - d.e₁ := by
  induction s with
  | nil => simp
  | cons g s ih =>
    have hg := hs g (by simp)
    have ih' := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons, Units.val_mul, mul_assoc, ih'.1, hg.1]
    · rw [List.prod_cons, Units.val_mul, ← mul_assoc, hg.2, ih'.2]

theorem w892238 {c' : ℕ} {h : w295602 n ℚ_[l]} {r : ℝ} {u : w872068 n l}
    (hu : w265173 L (w972854 l) c' (LinearMap.range d.e.mulVecLin) h r u) :
    u.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * u.1 = 1 - d.e₁ := by
  obtain ⟨s, -, rfl, hs⟩ := hu
  exact w792422 d s fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    exact w370815 d ((w472838 d).1 (Submodule.mem_inf.1 hy).1) hex

theorem w364511 {y : w295602 n ℚ_[l]} {g g' : w872068 n l} (h1 : w213904 L y g) (h2 : w213904 L y g') : g = g' :=
  Units.ext (h1.2.trans h2.2.symm)

theorem w002159 (hconj : ∀ y g (k : w872068 n l), w213904 L y g → w954675 L k.1 → w213904 L (k.1 *ᵥ y) (k * g * k⁻¹))
    {c' : ℕ} {h : w295602 n ℚ_[l]} {r : ℝ} {u : w872068 n l}
    (hu : w265173 L (w972854 l) c' (LinearMap.range d.e.mulVecLin) h r u) : w * u = u * w := by
  have hwG := (w852756 d.ww.1).1.1
  obtain ⟨s, -, rfl, hs⟩ := hu
  have w221939 : ∀ g ∈ s, w * g = g * w := fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    have hwy : w.1 *ᵥ y = y := by
      rw [← (w472838 d).1 (Submodule.mem_inf.1 hy).1, mulVec_mulVec, d.ww.2.1]
    have h3 := hconj y g w hex hwG
    rw [hwy] at h3
    have := w364511 h3 hex
    calc w * g = w * g * w⁻¹ * w := by group
      _ = g * w := by rw [this]
  clear hs
  induction s with
  | nil => simp
  | cons g s ih =>
    have ih' := ih fun x hx => w221939 x (List.mem_cons_of_mem _ hx)
    calc w * (g :: s).prod = (w * g) * s.prod := by rw [List.prod_cons, mul_assoc]
      _ = g * (w * s.prod) := by rw [w221939 g (by simp), mul_assoc]
      _ = g * (s.prod * w) := by rw [ih']
      _ = (g :: s).prod * w := by rw [List.prod_cons, mul_assoc]

end w497388

section w024585
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {v : Val K}

theorem w870892 {M : w427199 n K} {ε : ℝ} (h : w779333 v ε (M - 1)) (hε : ε ≤ 1) : w779333 v 1 M := by
  have := w779333.add (w456729 h hε) (w770000 (v := v))
  simpa using this

theorem w545981 {A B : w427199 n K} {ε ε' : ℝ} (hA : w779333 v 1 A) (hB : w779333 v ε (B - 1)) (hA' : w779333 v ε' (A - 1))
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : w779333 v (max ε ε') (A * B - 1) := by
  have e : A * B - 1 = A * (B - 1) + (A - 1) := by noncomm_ring
  rw [e]
  exact w779333.add (w456729 (by simpa using hA.mul hB zero_le_one hε) (le_max_left _ _)) (w456729 hA' (le_max_right _ _))

theorem w875976 {r : ℝ} {g : GL (Fin n) K} (h : g ∈ w943703 L v r) : w779333 v |r| (g.1 - 1) ∧ w779333 v |r| (g⁻¹.1 - 1) := by
  obtain ⟨-, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨b.1.2, b.2.2⟩

theorem w774325 {r : ℝ} {g : GL (Fin n) K} (hG : g ∈ G L K) (h1 : w779333 v 1 g.1) (h2 : w779333 v 1 g⁻¹.1)
    (h3 : w779333 v |r| (g.1 - 1)) (h4 : w779333 v |r| (g⁻¹.1 - 1)) : g ∈ w943703 L v r :=
  Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

theorem w044242 {h : w295602 n K} {r : ℝ} {g : GL (Fin n) K} (h1 : w779333 v 1 g.1) (h2 : w779333 v 1 g⁻¹.1)
    (a1 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → v080436 v s x → ∃ y ∈ lo L h i, v080436 v s y ∧ v080436 v (|r| * s) (g.1 *ᵥ x - y))
    (a2 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → v080436 v s x → ∃ y ∈ lo L h i, v080436 v s y ∧ v080436 v (|r| * s) (g⁻¹.1 *ᵥ x - y)) :
    g ∈ w646443 L v h r := (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩

theorem w631524 {h : w295602 n K} {M : w427199 n K} {i : ℤ} {x y : w295602 n K} {s ε : ℝ} (hM : w779333 v 1 M) (hs : 0 ≤ s)
    (hx : v080436 v s x) (hy : y ∈ lo L h i) (he : v080436 v (ε * s) (M *ᵥ x - y)) (hε : ε ≤ 1) (hε0 : 0 ≤ ε) :
    ∃ y ∈ lo L h i, v080436 v s y ∧ v080436 v (ε * s) (M *ᵥ x - y) := by
  refine ⟨y, hy, ?_, he⟩
  have h1 : v080436 v s (M *ᵥ x) := by simpa using hM.v821038 hx zero_le_one hs
  have h2 : v080436 v s (M *ᵥ x - y) := w762555 he (by nlinarith)
  have := w092959 h1 h2
  simpa using this

theorem w554700 {g g' : w427199 n K} (hg : w954675 L g) {h y : w295602 n K} {i : ℤ} (hy : y ∈ wt L h i) :
    g *ᵥ y ∈ wt L (g *ᵥ h) i := by
  rw [w250258] at *
  rw [mulVec_mulVec, ← hg, ← mulVec_mulVec, hy, mulVec_smul]

theorem w812166 {g : w427199 n K} (hg : w954675 L g) {h y : w295602 n K} {i : ℤ} (hy : y ∈ lo L h i) :
    g *ᵥ y ∈ lo L (g *ᵥ h) i := by
  have : lo L h i ≤ (lo L (g *ᵥ h) i).comap g.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact w103552 hj (w554700 (g' := g) hg hz)
  exact this hy

theorem w115481 {c : ℕ} {g : GL (Fin n) K} (hg : w954675 L g.1) {h : w295602 n K} (hz : w873665 L c h) : w873665 L c (g.1 *ᵥ h) := by
  unfold w873665 at *
  refine eq_top_iff.2 fun z _ => ?_
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i).comap g.1.mulVecLin :=
    iSup₂_le fun i hi y hy => by
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ h) j) i hi) (w554700 (g' := g.1) hg hy)
  have := hle (by rw [hz]; exact Submodule.mem_top (x := g⁻¹.1 *ᵥ z))
  simpa [Submodule.mem_comap, mulVec_mulVec] using this

end w024585

section w342686
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

include d in
theorem w889608 : (w825663 L ℚ_[l]).det ≠ 0 := by
  intro h0
  have := d.ok.1.2
  rw [h0, mul_zero, AbsoluteValue.map_zero, mul_zero] at this
  exact absurd this (by norm_num)

include d in
theorem w502231 (h0 : β = 0) : l ≠ 3 := by
  rintro rfl
  have h := d.ok.1.2
  have hc : n + 2 ≤ c := d.ok.1.1
  rw [h0, pow_zero, one_mul] at h
  have e : (w825663 L ℚ_[3]).det = (((w825663 L ℤ).det : ℤ) : ℚ_[3]) := (Int.cast_det (w825663 L ℤ)).symm
  have e2 : ((2 * c).factorial : ℚ_[3]) * (w825663 L ℚ_[3]).det = ((((2 * c).factorial : ℤ) * (w825663 L ℤ).det : ℤ) : ℚ_[3]) := by
    rw [e]; push_cast; ring
  have hd : ((3 : ℕ) : ℤ) ∣ ((2 * c).factorial : ℤ) * (w825663 L ℤ).det :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by norm_num) (by omega))) _
  have hlt := (Padic.norm_intCast_lt_one_iff (p := 3)).2 hd
  change (1 : ℝ) ≤ ‖((2 * c).factorial : ℚ_[3]) * (w825663 L ℚ_[3]).det‖ at h
  rw [e2] at h
  linarith

theorem w804750 : (l : ℝ)⁻¹ ≤ ‖(3 : ℚ_[l])‖ ∧ ‖(3 : ℚ_[l])‖ ≤ 1 := by
  have hl := (Fact.out : l.Prime)
  have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
  by_cases e : l = 3
  · subst e; rw [h3, Padic.norm_p]; constructor
    · push_cast; rfl
    · norm_num
  · have : ‖(3 : ℚ_[l])‖ = 1 := by
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    rw [this]
    exact ⟨inv_le_one_of_one_le₀ w937898, le_rfl⟩

include d in
theorem w385181 (D C : ℕ) (hC : D + 1 ≤ C) : ((l : ℝ) ^ β) ^ D / (l : ℝ) ^ (C * β) ≤ ‖(3 : ℚ_[l])‖ := by
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rcases Nat.eq_zero_or_pos β with h0 | hβ
  · subst h0
    have : ‖(3 : ℚ_[l])‖ = 1 := by
      have e := w502231 d rfl
      have hl := (Fact.out : l.Prime)
      have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    simp [this]
  · refine le_trans ?_ (w804750 (l := l)).1
    rw [div_le_iff₀ (pow_pos w308160 _), le_inv_mul_iff₀ w308160]
    calc (l : ℝ) * ((l : ℝ) ^ β) ^ D ≤ (l : ℝ) ^ β * ((l : ℝ) ^ β) ^ D := by
          gcongr; exact le_self_pow₀ w937898 (by omega)
      _ = (l : ℝ) ^ ((D + 1) * β) := by ring
      _ ≤ (l : ℝ) ^ (C * β) := pow_le_pow_right₀ w937898 (by nlinarith)

theorem w965099 {C : ℕ} {k : w872068 n l} (hk : k ∈ d.P C) : k ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ ∧
    k ∈ v888293 {d.e, w.1} ∧ k ∈ v817048 (d.x - d.e *ᵥ d.x) ∧ k ∈ w646443 L (w972854 l) d.h ((l : ℝ) ^ (a + C * β))⁻¹ ∧
    k ∈ w646443 L (w972854 l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ := by
  simp only [w449706.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.1.1.2, hk.1.2, hk.2⟩

end w342686

section w873199
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K]

theorem w844494 {a b : w295602 n K} (h : ad L K a *ᵥ b = 0) : ad L K a * ad L K b = ad L K b * ad L K a := by
  have := w581521.L.w343292 (L := L) a b
  rw [h, w581521.L.w611040] at this
  exact sub_eq_zero.1 this.symm

theorem w518719 {c : ℕ} {h : w295602 n K} (hz : w873665 L c h) (ρ : ℤ → w427199 n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (i : ℤ) (z : w295602 n K) :
    ρ i *ᵥ z ∈ wt L h i := by
  have : ad L K h * ρ i = (i : K) • ρ i := w566928 hz fun j _ y hy => by
    rw [← mulVec_mulVec, smul_mulVec]
    by_cases hji : j = i
    · subst hji; rw [((hρ j j y hy).1 rfl)]; exact w250258.1 hy
    · rw [(hρ i j y hy).2 hji, mulVec_zero, smul_zero]
  rw [w250258, mulVec_mulVec, this, smul_mulVec]

theorem w327884 {c : ℕ} {h : w295602 n K} (hz : w873665 L c h) (ρ : ℤ → w427199 n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (z : w295602 n K) :
    z = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i *ᵥ z := by
  have h1 : (1 : w427199 n K) = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i := w566928 hz fun j hj y hy => by
    rw [one_mulVec, Matrix.sum_mulVec, Finset.sum_eq_single j]
    · exact ((hρ j j y hy).1 rfl).symm
    · intro i _ hij; exact (hρ i j y hy).2 (Ne.symm hij)
    · intro hj'; exact absurd (Finset.mem_Icc.2 hj) hj'
  conv_lhs => rw [← one_mulVec z, h1]
  rw [Matrix.sum_mulVec]
end w873199

section w067954
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

theorem w668026 : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h = ad L ℚ_[l] d.h * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.h *ᵥ d.x = 0 := by simpa [w250258] using d.ty.1.w084346.2.2.1
  exact (w844494 h0).symm

theorem w921785 {y : w295602 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.x *ᵥ y ∈ LinearMap.range d.e.mulVecLin := by
  rw [w472838] at hy ⊢
  have : ad L ℚ_[l] d.x *ᵥ y = d.e *ᵥ (ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ y) := by
    conv_lhs => rw [← hy]
    rw [mulVec_mulVec, w977994 d, ← mulVec_mulVec]
  rw [this, mulVec_mulVec, d.ty.1.w319400.1]

theorem w277138 {y : w295602 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.h *ᵥ y ∈ LinearMap.range d.e.mulVecLin :=
  w785282 d d.h ((w472838 d).2 d.ty.1.mem.1) y hy

theorem w690213 {w661683 : ℕ} (hg : w485211 L l β w661683 c) {y : w295602 n ℚ_[l]} {k : ℤ}
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (w352298 : y ∈ lo L (-d.h) (-1)) (hyx : y ∈ wt L d.x k)
    (hk : ¬ |k| ≤ 1) : y = 0 := by
  have hb : v080436 (w972854 l) ((l : ℝ) ^ β) d.h := d.w236842.1 d.h (by simp)
  choose ρ hρ using fun i : ℤ => hg d.h d.ty.1.w084346.1 hb {i}
  have w694965 : ∀ i j, ∀ y ∈ wt L d.h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0) := fun i j y hy =>
    ⟨fun e => ((hρ i).2.2 j y hy).1 (by simp [e]), fun e => ((hρ i).2.2 j y hy).2 (by simpa using e)⟩
  rw [w327884 d.ty.1.w084346.1 ρ w694965 y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ρ i *ᵥ y ∈ LinearMap.range d.e.mulVecLin := w746555 (hρ i).1 _ (fun z hz => w277138 d hz) y hyV
  have h2 : ρ i *ᵥ y ∈ wt L d.x k :=
    w746555 (hρ i).1 (wt L d.x k) (fun z hz => w582904 (w668026 d).symm hz) y hyx
  have h3 := w518719 d.ty.1.w084346.1 ρ w694965 i y
  by_cases hi : i = 0
  · subst hi
    have hle : lo L (-d.h) (-1) ≤ LinearMap.ker (ρ 0).mulVecLin := iSup₂_le fun j hj z hz => by
      have := (w694965 0 (-j) z (w062668.1 hz)).2 (by omega)
      simpa using this
    simpa using hle w352298
  · by_contra w713276
    exact hk (d.ty.1.w692204 _ i k ((w472838 d).1 h1) h3 h2 w713276 hi).1

theorem w971956 {w661683 : ℕ} (hg : w485211 L l β w661683 c) {y : w295602 n ℚ_[l]} {r : ℝ} (hr : 0 ≤ r)
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (w352298 : y ∈ lo L (-d.h) (-1)) (hy : v080436 (w972854 l) r y) :
    v080436 (w972854 l) ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ w661683 * r)) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨π, hπ⟩ := w633755 d hg
  have hπ' : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) :=
    fun i j y hy => (hπ i).2.2 j y hy
  have hs := w978442 d π hπ' (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => w212911 d hy)
  have hxh : ad L ℚ_[l] d.x * ad L ℚ_[l] (-d.h) = ad L ℚ_[l] (-d.h) * ad L ℚ_[l] d.x := by
    rw [w581521.L.w846479, mul_neg, neg_mul, w668026 d]
  have hB : (0 : ℝ) ≤ (l : ℝ) ^ a * (((l : ℝ) ^ β) ^ w661683 * r) := mul_nonneg (by positivity) (mul_nonneg (by positivity) hr)
  rw [hs, Matrix.sum_mulVec]
  intro p
  rw [Finset.sum_apply]
  refine v660036 _ hB fun i _ => ?_
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]
  by_cases hk : |i| ≤ 1
  · have h1 : ‖(l : ℚ_[l]) ^ (-((a : ℤ) * i))‖ ≤ (l : ℝ) ^ a := by
      rw [Padic.norm_p_zpow, neg_neg, ← zpow_natCast]
      apply zpow_le_zpow_right₀ w937898
      have := abs_le.1 hk
      have ha : (0 : ℤ) ≤ a := by positivity
      nlinarith
    exact mul_le_mul h1 ((hπ i).2.1.v821038 hy (by positivity) hr p) ((w972854 l).ν.nonneg _) (by positivity)
  · have h0 : π i *ᵥ y = 0 := w690213 d hg
      (w746555 (hπ i).1 _ (fun z hz => w921785 d hz) y hyV)
      (w746555 (hπ i).1 (lo L (-d.h) (-1)) (fun z hz => w651769 hxh (-1) hz) y w352298)
      (w518719 d.ty.1.w084346.2.1 π hπ' i y) hk
    rw [h0, Pi.zero_apply, AbsoluteValue.map_zero, mul_zero]; exact hB

end w067954

section w161606
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

theorem w614829 {z : w295602 n ℚ_[l]} {M : w427199 n ℚ_[l]} (hz : Commute (ad L ℚ_[l] z) M) {G' : w872068 n l} (hG' : w213904 L z G') :
    Commute G'.1 M := by
  rw [hG'.2]; unfold IsNilpotent.exp
  exact Commute.sum_left _ _ _ fun i _ => (hz.pow_left i).smul_left _

theorem w224951 : t⁻¹.1 * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * t⁻¹.1 := by
  obtain ⟨w449538, w125360⟩ := w036934 d
  obtain ⟨⟨-, w989014⟩, -, -⟩ := w852756 w449538
  have w266023 : t⁻¹.1 *ᵥ d.h' = d.h' := by
    conv_lhs => rw [← w125360]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [w989014, w266023]

theorem w084639 {w661683 w110973 w929030 C : ℕ} (hC : w110973 + w661683 + w929030 + 2 ≤ C) (hg : w485211 L l β w661683 c)
    (hgu : w896646 L ℚ_[l] ≤ G L ℚ_[l])
    (hconj : ∀ y g (k : w872068 n l), w213904 L y g → w954675 L k.1 → w213904 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (w354342 : ∀ y, IsNilpotent (ad L ℚ_[l] y) → ∃ g, w213904 L y g ∧ w213904 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ (l : ℝ) ^ β →
      v080436 (w972854 l) r y → w779333 (w972854 l) (((l : ℝ) ^ β) ^ w110973 * r) (g.1 - 1))
    {q : w872068 n l} {y : w295602 n ℚ_[l]} (hyV : y ∈ LinearMap.range d.e.mulVecLin) (w352298 : y ∈ lo L (-d.h) (-1))
    (hy : v080436 (w972854 l) (((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹) y) (hq : w213904 L y q) :
    t⁻¹ * q * t ∈ d.K' := by
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w911238 : (l : ℝ) ≠ 0 := w308160.ne'
  have w055743 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨w449538, w125360⟩ := w036934 d
  obtain ⟨⟨w757326, w989014⟩, -, -⟩ := w852756 w449538
  have hQ : w213904 L (t⁻¹.1 *ᵥ y) (t⁻¹ * q * t) := by simpa using hconj y q t⁻¹ hq w989014
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have w333658 : v080436 (w972854 l) ((l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ w661683 * (((l : ℝ) ^ β) ^ w929030 *
      ((l : ℝ) ^ (a + C * β))⁻¹)))) (t⁻¹.1 *ᵥ y) := by
    rw [hti, ← mulVec_mulVec]
    exact d.w236842.2.2.2.2.v821038 (w971956 d hg hr0 hyV w352298 hy) w055743 (by positivity)
  have e1 : (l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ w661683 * (((l : ℝ) ^ β) ^ w929030 *
      ((l : ℝ) ^ (a + C * β))⁻¹))) = ((l : ℝ) ^ β) ^ (w661683 + w929030 + 1) / (l : ℝ) ^ (C * β) := by
    rw [pow_add (l : ℝ) a]; field_simp; ring
  have hz : v080436 (w972854 l) (((l : ℝ) ^ β) ^ (w661683 + w929030 + 1) / (l : ℝ) ^ (C * β)) (t⁻¹.1 *ᵥ y) := e1 ▸ w333658
  have w833284 : ((l : ℝ) ^ β) ^ (w661683 + w929030 + 1) / (l : ℝ) ^ (C * β) ≤ (l : ℝ) ^ β := by
    rw [div_le_iff₀ (pow_pos w308160 _)]
    calc ((l : ℝ) ^ β) ^ (w661683 + w929030 + 1) = (l : ℝ) ^ β * (l : ℝ) ^ ((w661683 + w929030) * β) := by ring
      _ ≤ (l : ℝ) ^ β * (l : ℝ) ^ (C * β) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w937898 (by nlinarith)) w055743
  have w401770 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (w661683 + w929030 + 1) / (l : ℝ) ^ (C * β) := by positivity
  obtain ⟨g', w345067, w632790, w688265⟩ := w354342 _ hQ.1
  have w850544 : t⁻¹ * q * t = g' := w364511 hQ w345067
  obtain ⟨g'', w019450, -, w264841⟩ := w354342 (-(t⁻¹.1 *ᵥ y)) (by rw [w581521.L.w846479]; exact hQ.1.neg)
  have hQi : (t⁻¹ * q * t)⁻¹ = g'' := by rw [w850544]; exact w364511 w632790 w019450
  have hε : ((l : ℝ) ^ β) ^ w110973 * (((l : ℝ) ^ β) ^ (w661683 + w929030 + 1) / (l : ℝ) ^ (C * β)) ≤ ‖(3 : ℚ_[l])‖ := by
    rw [← mul_div_assoc, ← pow_add]; exact w385181 d _ C (by omega)
  have hn3 := w804750 (l := l)
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have w146387 : w779333 (w972854 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t).1 - 1) := by
    rw [h3a, w850544]; exact w456729 (w688265 _ w401770 w833284 hz) hε
  have w376242 : w779333 (w972854 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t)⁻¹.1 - 1) := by
    rw [h3a, hQi]; exact w456729 (w264841 _ w401770 w833284 (fun i => by simpa using hz i)) hε
  have w592612 : w779333 (w972854 l) 1 (t⁻¹ * q * t).1 := w870892 w146387 (by rw [h3a]; exact hn3.2)
  have w980992 : w779333 (w972854 l) 1 (t⁻¹ * q * t)⁻¹.1 := w870892 w376242 (by rw [h3a]; exact hn3.2)
  have w074307 : q ∈ G L ℚ_[l] := hgu (Subgroup.subset_closure ⟨y, hq⟩)
  have w180066 : t⁻¹ * q * t ∈ G L ℚ_[l] := mul_mem (mul_mem (inv_mem w449538) w074307) w449538
  have w853793 : t⁻¹ * q * t ∈ w513889 L l := show _ ∈ w943703 L (w972854 l) ‖(3 : ℚ_[l])‖ from
    w774325 w180066 w592612 w980992 w146387 w376242
  have w252622 : ad L ℚ_[l] d.h' *ᵥ (t⁻¹.1 *ᵥ y) = 0 := by
    have hy1 : d.e₁ *ᵥ y = y := w577978 d ((w472838 d).1 hyV)
    rw [mulVec_mulVec, ← w224951 d, ← mulVec_mulVec, ← hy1, mulVec_mulVec (M := ad L ℚ_[l] d.h'), w975470 d,
      zero_mulVec, mulVec_zero]
  have c1 : Commute (t⁻¹ * q * t).1 (ad L ℚ_[l] d.h') :=
    w614829 (show Commute (ad L ℚ_[l] d.h') _ from w844494 w252622).symm hQ
  have w578721 : w213904 L (-(t⁻¹.1 *ᵥ y)) (t⁻¹ * q * t)⁻¹ := by rw [w850544]; exact w632790
  have w202093 : ad L ℚ_[l] d.h' *ᵥ (-(t⁻¹.1 *ᵥ y)) = 0 := by rw [mulVec_neg, w252622, neg_zero]
  have c2 : Commute (t⁻¹ * q * t)⁻¹.1 (ad L ℚ_[l] d.h') :=
    w614829 (show Commute (ad L ℚ_[l] d.h') _ from w844494 w202093).symm w578721
  have w344882 : t⁻¹ * q * t ∈ w646443 L (w972854 l) d.h' ((l : ℝ) ^ a)⁻¹ := w044242 w592612 w980992
    (fun i x hx s hs hxs => ⟨_, w651769 c1.eq i hx, by simpa using w592612.v821038 hxs zero_le_one hs,
      by rw [sub_self]; exact w511512 (mul_nonneg (abs_nonneg _) hs)⟩)
    (fun i x hx s hs hxs => ⟨_, w651769 c2.eq i hx, by simpa using w980992.v821038 hxs zero_le_one hs,
      by rw [sub_self]; exact w511512 (mul_nonneg (abs_nonneg _) hs)⟩)
  exact Subgroup.mem_inf.2 ⟨w853793, w344882⟩

end w161606

section w708421
variable {R : Type} [Ring R]
theorem w053335 {k k' e : R} (h1 : k * k' = 1) (h3 : e * k = k * e) (h5 : e * e = e) :
    (e + (1 - e) * k) * (e + (1 - e) * k') = 1 := by
  linear_combination (norm := noncomm_ring) h5 - h5 * k' - k * h5 - h3 * e + (1 - e) * h1 + h5 * k * k' +
    (1 - e) * h3 * k'
theorem w058652 {g g' e k : R} (h1 : g' * g = 1) (h3 : e * g = g * e) (hE : (1 - e) * g = (1 - e) * k) :
    (g' * e + (1 - e)) * g = e + (1 - e) * k := by
  linear_combination (norm := noncomm_ring) h1 * e + g' * h3 + hE
theorem w512798 {u k e : R} (hu1 : e * u = u * e) (w029414 : (1 - e) * k = k * (1 - e)) (w904687 : (1 - e) * u = 1 - e)
    (w281942 : u * (1 - e) = 1 - e) : (e + (1 - e) * k) * u = u * (e + (1 - e) * k) := by
  linear_combination (norm := noncomm_ring) hu1 + w029414 * u + k * w904687 - w281942 * k - w029414
theorem w724614 {g e : R} (h5 : e * e = e) : (g * e + (1 - e)) * (1 - e) = 1 - e := by
  linear_combination (norm := noncomm_ring) h5 - g * h5
end w708421

section w792039
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

theorem w538371 : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') ∧ Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by
  obtain ⟨w449538, w125360⟩ := w036934 d
  obtain ⟨⟨w757326, -⟩, -, -⟩ := w852756 w449538
  have w566773 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [w757326, w125360]
  have w310461 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := w224951 d
  have w611366 := w497147 d (M := ad L ℚ_[l] d.h') (w959474 d).symm
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact w611366.2.mul_left w566773
  · rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]; exact w310461.mul_left w611366.1

theorem w355587 (s : List (w872068 n l)) (x : w872068 n l) : x⁻¹ * s.prod * x = (s.map fun q => x⁻¹ * q * x).prod := by
  induction s with
  | nil => simp
  | cons q s ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; group

theorem w377393 {c' : ℕ} {V : Submodule ℚ_[l] (w295602 n ℚ_[l])} {h : w295602 n ℚ_[l]} {r r' : ℝ} {u : w872068 n l}
    (hu : w265173 L (w972854 l) c' V h r u) (hr : r ≤ r') : w265173 L (w972854 l) c' V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu
  exact ⟨s, h1, h2, fun g hg => by obtain ⟨y, hy, hyr, hex⟩ := h3 g hg; exact ⟨y, hy, w762555 hyr hr, hex⟩⟩

end w792039

section w333880
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

theorem w498595 {C : ℕ} (hC : 4 ≤ C) {κ Y : w872068 n l} (w493947 : κ ∈ w646443 L (w972854 l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹)
    (w169478 : w779333 (w972854 l) |((l : ℝ) ^ (C * β))⁻¹| (κ.1 - 1))
    (hY : Y.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ.1) * (d.t₀⁻¹ * t).1) :
    w779333 (w972854 l) 1 Y.1 ∧ w779333 (w972854 l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) ∧
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → v080436 (w972854 l) s x → ∃ y ∈ lo L d.h' i, v080436 (w972854 l) s y ∧
      v080436 (w972854 l) (|((l : ℝ) ^ a)⁻¹| * s) (Y.1 *ᵥ x - y) := by
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hb1 := w052588 (l := l) β
  have w055743 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hm := d.w236842.2.2.2.1
  have hmi := d.w236842.2.2.2.2
  have w148147 : w779333 (w972854 l) ((l : ℝ) ^ β) (1 - d.e₁) := w421074 (w456729 w770000 hb1) d.w236842.2.2.1
  have w045884 : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 (pow_pos w308160 _))
  have w722820 : Y.1 - 1 = (d.t₀⁻¹ * t)⁻¹.1 * ((1 - d.e₁) * (κ.1 - 1)) * (d.t₀⁻¹ * t).1 := by
    rw [hY, show d.e₁ + (1 - d.e₁) * κ.1 = 1 + (1 - d.e₁) * (κ.1 - 1) by noncomm_ring, mul_add, add_mul, mul_one,
      Units.inv_mul, add_sub_cancel_left]
  have w924906 : ((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (pow_pos w308160 _), one_mul, ← pow_mul]
    exact pow_le_pow_right₀ w937898 (by nlinarith)
  have w162088 : w779333 (w972854 l) ((l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β) (Y.1 - 1) := by
    rw [w722820]; exact (hmi.mul (w148147.mul w169478 w055743 (abs_nonneg _)) w055743 (by positivity)).mul hm (by positivity) w055743
  have h3 := w385181 d 3 C (by omega)
  have w689217 : (l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    rw [w045884]; refine le_trans (le_of_eq ?_) h3; rw [div_eq_mul_inv]; ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have w390585 : w779333 (w972854 l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) := by rw [h3a]; exact w456729 w162088 w689217
  have w413901 : w779333 (w972854 l) 1 Y.1 := w870892 w390585 (by rw [h3a]; exact (w804750 (l := l)).2)
  refine ⟨w413901, w390585, fun i x hx s hs hxs => ?_⟩
  obtain ⟨w652546, w681645⟩ := w538371 d
  have w978027 := w651769 w652546.eq i hx
  obtain ⟨y₁, hy₁, -, w097098⟩ := w419229 w493947 i _ w978027 ((l : ℝ) ^ β * s) (mul_nonneg w055743 hs) (hm.v821038 hxs w055743 hs)
  have ce : d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := d.cut.1 d.h'
  have w879939 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hy₀ : (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) ∈ lo L d.h' i :=
    w651769 w681645.eq i (Submodule.add_mem _ (w651769 ce i w978027) (w651769 w879939 i hy₁))
  have w032394 : Y.1 *ᵥ x - (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) =
      (d.t₀⁻¹ * t)⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) - y₁)) := by
    rw [hY]; simp only [← mulVec_mulVec, add_mulVec, mulVec_sub, mulVec_add]; abel
  have w939143 := hmi.v821038 (w148147.v821038 w097098 w055743 (mul_nonneg (abs_nonneg _) (mul_nonneg w055743 hs))) w055743
    (mul_nonneg w055743 (mul_nonneg (abs_nonneg _) (mul_nonneg w055743 hs)))
  have hra : |((l : ℝ) ^ a)⁻¹| = ((l : ℝ) ^ a)⁻¹ := abs_of_pos (inv_pos.2 (pow_pos w308160 _))
  have w033726 : |((l : ℝ) ^ (a + C * β))⁻¹| = ((l : ℝ) ^ a)⁻¹ * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (pow_pos w308160 _)), pow_add, mul_inv]
  have hfin : (l : ℝ) ^ β * ((l : ℝ) ^ β * (|((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s))) ≤
      |((l : ℝ) ^ a)⁻¹| * s := by
    rw [w033726, hra]
    calc _ = (((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹) * (((l : ℝ) ^ a)⁻¹ * s) := by ring
      _ ≤ 1 * (((l : ℝ) ^ a)⁻¹ * s) := mul_le_mul_of_nonneg_right w924906 (mul_nonneg (inv_nonneg.2 (by positivity)) hs)
      _ = _ := one_mul _
  rw [← w032394] at w939143
  exact w631524 w413901 hs hxs hy₀ (w762555 w939143 hfin)
    (by rw [hra]; exact inv_le_one_of_one_le₀ (one_le_pow₀ w937898)) (abs_nonneg _)

end w333880

section w760348
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

theorem w255242 {g : w872068 n l} (w839725 : g ∈ G L ℚ_[l]) (hgh : g.1 *ᵥ d.h = d.h) (w731111 : w * g = g * w) {ε : ℝ}
    (hε0 : 0 ≤ ε) (h1 : w779333 (w972854 l) ε (g.1 - 1)) (h2 : w779333 (w972854 l) ε (g⁻¹.1 - 1))
    (hε : ε * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖) :
    ∃ m₁ : w872068 n l, m₁ ∈ w513889 L l ⊓ v888293 {δ.1, w.1} ∧ m₁⁻¹.1 = g⁻¹.1 * d.e₁ + (1 - d.e₁) := by
  obtain ⟨⟨w783283, w559625⟩, w783857, w498667⟩ := w852756 w839725
  have he : d.e₁ * d.e₁ = d.e₁ := d.cut.2.1
  have c1 : d.e₁ * g.1 = g.1 * d.e₁ := w783857 _ d.cut.1
  have c2 : d.e₁ * g⁻¹.1 = g⁻¹.1 * d.e₁ := w498667 _ d.cut.1
  let m₁ : w872068 n l := ⟨g.1 * d.e₁ + (1 - d.e₁), g⁻¹.1 * d.e₁ + (1 - d.e₁), w487117 (Units.mul_inv g) c2 he,
    w487117 (Units.inv_mul g) c1 he⟩
  have w589132 : (1 - d.e₁) ∈ w481399 L ℚ_[l] := by
    intro x; rw [sub_mul, mul_sub, one_mul, mul_one, d.cut.1 x]
  have w403411 : w954675 L m₁.1 := fun x => by
    have hx : ad L ℚ_[l] (m₁.1 *ᵥ x) = g.1 * d.e₁ * ad L ℚ_[l] x * g⁻¹.1 + (1 - d.e₁) * ad L ℚ_[l] x := by
      show ad L ℚ_[l] ((g.1 * d.e₁ + (1 - d.e₁)) *ᵥ x) = _
      rw [add_mulVec, w581521.L.w512220, ← mulVec_mulVec, w783283.w819044 (Units.mul_inv g), w601580 d.cut.1, w601580 w589132]
      simp only [mul_assoc]
    rw [hx]
    exact w918923 (Units.inv_mul g) (d.cut.1 x) c1 c2 he
  have w890419 : w954675 L m₁⁻¹.1 := w403411.v308409 (Units.mul_inv m₁)
  have hcz : ∀ z ∈ w481399 L ℚ_[l], z * m₁.1 = m₁.1 * z := fun z hz =>
    w468241 (w783857 z hz) (w032353 (w889608 d) hz d.cut.1)
  have w797165 : ∀ z ∈ w481399 L ℚ_[l], z * m₁⁻¹.1 = m₁⁻¹.1 * z := fun z hz =>
    w468241 (w498667 z hz) (w032353 (w889608 d) hz d.cut.1)
  have w763151 : m₁ ∈ G L ℚ_[l] := Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨w403411, w890419⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 hcz, Submonoid.mem_centralizer_iff.2 w797165⟩⟩
  have w055743 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have w148147 := d.w236842.2.2.1
  have hm1 : m₁.1 - 1 = (g.1 - 1) * d.e₁ := by show g.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have w304552 : m₁⁻¹.1 - 1 = (g⁻¹.1 - 1) * d.e₁ := by show g⁻¹.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have w747348 : w779333 (w972854 l) |‖(3 : ℚ_[l])‖| (m₁.1 - 1) := by rw [hm1, h3a]; exact w456729 (h1.mul w148147 hε0 w055743) hε
  have w583709 : w779333 (w972854 l) |‖(3 : ℚ_[l])‖| (m₁⁻¹.1 - 1) := by rw [w304552, h3a]; exact w456729 (h2.mul w148147 hε0 w055743) hε
  have w074350 := (w804750 (l := l)).2
  have w053404 : m₁ ∈ w513889 L l := show _ ∈ w943703 L (w972854 l) ‖(3 : ℚ_[l])‖ from
    w774325 w763151 (w870892 w747348 (by rw [h3a]; exact w074350)) (w870892 w583709 (by rw [h3a]; exact w074350)) w747348 w583709
  have w681542 : m₁.1 * (1 - d.e₁) = 1 - d.e₁ := w724614 he
  have w223539 : d.e₁ *ᵥ d.h = d.h := w577978 d d.ty.1.mem.1
  have w057946 : g⁻¹.1 *ᵥ d.h = d.h := by
    conv_lhs => rw [← hgh]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hfx : m₁ ∈ v817048 d.h := (Submonoid.mem_units_iff _ _).2
    ⟨by show (g.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, w223539, hgh, sub_mulVec, one_mulVec, w223539, sub_self, add_zero],
     by show (g⁻¹.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, w223539, w057946, sub_mulVec, one_mulVec, w223539, sub_self, add_zero]⟩
  have hδ : m₁ ∈ v888293 {δ.1} := (d.ww.2.2 m₁ w763151).1 w681542 hfx
  have hwG := (w852756 d.ww.1).2
  have hwe : w.1 * d.e₁ = d.e₁ * w.1 := (hwG.1 _ d.cut.1).symm
  have w316762 : w.1 * g.1 = g.1 * w.1 := by rw [← Units.val_mul, w731111, Units.val_mul]
  have w551753 : w.1 * g⁻¹.1 = g⁻¹.1 * w.1 := by
    have : w * g⁻¹ = g⁻¹ * w := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, w731111, inv_mul_cancel_left]
    rw [← Units.val_mul, this, Units.val_mul]
  have hw1 : w.1 * m₁.1 = m₁.1 * w.1 := w468241 w316762 hwe
  have w503105 : w.1 * m₁⁻¹.1 = m₁⁻¹.1 * w.1 := w468241 w551753 hwe
  have w943137 := w343766 hδ
  have w672386 : m₁ ∈ v888293 {δ.1, w.1} := (Submonoid.mem_units_iff _ _).2
    ⟨Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact w943137.1 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hw1,
    Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact w943137.2 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact w503105⟩
  exact ⟨m₁, Subgroup.mem_inf.2 ⟨w053404, w672386⟩, rfl⟩

end w760348

theorem w528437 (w768197 : w920562) (hU : w981869) (hE : w643235) (hG : w681509) : w024916 := by
  intro c
  obtain ⟨w929030, hCF⟩ := w768197 c
  obtain ⟨w685684, w768911⟩ := hU c
  obtain ⟨w110973, hCE⟩ := hE c
  obtain ⟨w661683, w868705⟩ := hG c
  refine ⟨2 * (w110973 + w661683 + w929030 + w685684 + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (w972854 l) _ d.ok.1
  have hU' := w768911 n L ℚ_[l] (w972854 l) _ d.ok.1
  have w745764 := hCE n L ℚ_[l] (w972854 l) _ d.ok.1
  have hg : w485211 L l β w661683 c := w868705 n L ℚ_[l] (w972854 l) _ d.ok.1
  intro k hk
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w591485 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := w052588 β
  have w055743 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have w982313 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos w308160 _
  obtain ⟨w370123, w919747, -, w087176, w681780⟩ := w965099 d hk
  obtain ⟨w009056, w578897, hki⟩ := w814451 w370123
  obtain ⟨w010802, w719053⟩ := w875976 w370123
  obtain ⟨⟨w119781, w503587⟩, w860707, w526752⟩ := w852756 w009056
  have hce := w343766 w919747
  have w958288 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have w368782 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have w514821 : v080436 (w972854 l) ((l : ℝ) ^ β) d.h := d.w236842.1 d.h (by simp)
  have w223575 : d.h ∈ LinearMap.range d.e.mulVecLin := (w472838 d).2 d.ty.1.mem.1
  have hz := d.ty.1.w084346.1
  have w045884 : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 w982313)
  have hz2 : w873665 L c (k⁻¹.1 *ᵥ d.h) := w115481 (g := k⁻¹) w503587 hz
  have w596422 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (w472838 d).2 (by
    rw [mulVec_mulVec, w958288, ← mulVec_mulVec, d.ty.1.mem.1])
  have w058584 : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have w980278 : v080436 (w972854 l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := w719053.v821038 w514821 (abs_nonneg _) w055743
    rw [w045884, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ w982313 (pow_le_pow_right₀ w937898 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have w718680 : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left w055743 (inv_le_one_of_one_le₀ (one_le_pow₀ w937898))
  have w327800 : ((l : ℝ) ^ β) ^ w929030 ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ w937898 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have w751357 : ((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos w308160 _), one_mul]
    exact w327800.trans_lt (pow_lt_pow_right₀ w591485 (by have := d.ok.2; omega))
  have w993545 : ∀ i, w623087 (w972854 l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := w812166 w119781 (Submodule.mem_inf.1 hx).2; rwa [w058584] at this
      obtain ⟨y, hy, w336925, w446436⟩ := w419229 (inv_mem w087176) i _ hkx s hs (by simpa using w578897.v821038 hxs zero_le_one hs)
      refine ⟨y, hy, w336925, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at w446436; exact w446436
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(w472838 d).2 ?_, w812166 w503587 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, w958288, ← mulVec_mulVec, (w472838 d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', w004599⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz w514821 (w785282 d) w223575 hr0 hrs w718680).1
    (w601765 d) hz2 w596422 w980278 w751357 w993545

  have w920765 : ((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := w751357.le.trans hb1
  have w535795 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have w748506 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ w929030 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have w307693 : ((l : ℝ) ^ β) ^ w929030 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left w055743 (by rw [mul_inv_le_iff₀ w982313, one_mul]; exact w327800)
  have w081848 : v080436 (w972854 l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using w514821 i
  have w079495 := (hU' _ d.h _ hz w514821 (w785282 d) w223575 w535795 w920765).2 u hu
  have w215240 := (hU' _ (-d.h) _ (w055779 hz) w081848 (w785282 d) (neg_mem w223575) w748506 w307693).2 u' hu'
  have w778901 := (hU' _ d.h _ hz w514821 (w785282 d) w223575 w535795 w920765).2 u⁻¹ w079495.2.2.1
  have w335678 := (hU' _ (-d.h) _ (w055779 hz) w081848 (w785282 d) (neg_mem w223575) w748506 w307693).2 u'⁻¹ w215240.2.2.1
  have huG : u ∈ G L ℚ_[l] := w745764.1 w079495.1
  have w913358 : u' ∈ G L ℚ_[l] := w745764.1 w215240.1
  have w839725 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem w009056 huG) w913358
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← w004599, w058584]
  have hwk : w * k = k * w := Units.ext (by simpa using w368782)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [w002159 d w745764.2.1 hu]; group
  have w694113 : k * u * (w * u') = k * u * u' * w := by rw [w002159 d w745764.2.1 hu']; group
  have w731111 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans w694113)
  have w335074 : ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := w385181 d (w685684 + w929030 + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have w941249 : ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (w335074.trans (w804750 (l := l)).2)
  have w316566 : ((l : ℝ) ^ β) ^ w685684 * (((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ w685684 * (((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ w982313 (pow_le_pow_right₀ w937898 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ w685684 * (((l : ℝ) ^ β) ^ w929030 * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ w685684 * (((l : ℝ) ^ β) ^ w929030 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have w208376 : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [w045884]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := w456729 w079495.2.1 w316566
  have w826580 : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := w215240.2.1; rw [hε2] at this; exact this
  have w215903 := w456729 w010802 w208376
  have hku : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using w545981 w578897 hu1 w215903 hε0 hε0
  have hg1 : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using w545981 (w870892 hku w941249) w826580 hku hε0 hε0
  have hv1 : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := w335678.2.1; rw [hε2] at this; exact this
  have w291978 := w456729 w778901.2.1 w316566
  have w677075 := w456729 w719053 w208376
  have hvu : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using w545981 (w870892 hv1 w941249) w291978 hv1 hε0 hε0
  have w317044 : w779333 (w972854 l) (((l : ℝ) ^ β) ^ (w685684 + w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using w545981 (w870892 hvu w941249) w677075 hvu hε0 hε0
  obtain ⟨m₁, hm₁, w903871⟩ := w255242 d w839725 hgh w731111 hε0 hg1 w317044 w335074
  have w933107 : ((l : ℝ) ^ β) ^ w929030 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (w929030 + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (w929030 + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ w937898 (by
        calc C / 2 * β + β * (w929030 + 1) = (C / 2 + (w929030 + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (w929030 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ w982313, le_inv_mul_iff₀ (pow_pos w308160 _)]; exact key
  have w371901 := w377393 w215240.2.2.1 w933107

  obtain ⟨w449538, -⟩ := w036934 d
  have w783857 := (w852756 w839725).2.1
  have w029414 : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, w860707 _ d.cut.1]
  have w597725 : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, w526752 _ d.cut.1]
  have w904687 := (w892238 d hu).2
  have w504623 := w892238 d hu'
  have w109029 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, w029414, mul_assoc k.1, w904687, mul_assoc, w504623.2]
  obtain ⟨k₂, w443083, w119697⟩ : ∃ k₂ : w872068 n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, w053335 (Units.mul_inv k) (w860707 _ d.cut.1) d.cut.2.1, w053335 (Units.inv_mul k) (w526752 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have w259516 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, w903871, w443083]; exact w058652 (Units.inv_mul _) (w783857 _ d.cut.1) w109029)
  have w324254 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, w443083]
    exact w512798 ((w852756 w913358).2.1 _ d.cut.1) w029414 w504623.2 w504623.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [w259516, ← w324254, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have w431410 := (w497147 d (d.cut.1 d.x)).1
  have w756927 := (w359268 d).1
  have w460386 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left w431410.symm).eq.trans w756927
  have w537805 : ∀ κ : w427199 n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ w529410 => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, w431410.eq, w756927]
    have w079641 : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, w529410, mul_assoc, w460386]
    have w736750 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, w079641, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [w736750]
  have w573381 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, w443083]; exact w537805 _ w029414
  have w731994 : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, w119697]
    exact w537805 _ w597725
  have A1 := w498595 d (C := C) (by omega) w681780 w010802 w573381
  have A2 := w498595 d (C := C) (by omega) (κ := k⁻¹) (inv_mem w681780) w719053 w731994
  have w764194 : m₁ ∈ G L ℚ_[l] := (w814451 (Subgroup.mem_inf.1 hm₁).1).1
  have w210153 : k₂ ∈ G L ℚ_[l] := w259516 ▸ mul_mem (inv_mem w764194) w839725
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ w943703 L (w972854 l) ‖(3 : ℚ_[l])‖ from
      w774325 (mul_mem (mul_mem (inv_mem w449538) w210153) w449538) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     w044242 A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, w874173⟩ := w079495.2.2.1
    rw [hs, w355587]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := w874173 q hq
    exact w084639 d (by omega) hg w745764.1 w745764.2.1 w745764.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, w371901, ?_⟩
  rw [hX]; exact mul_mem hA hB

end w581521.w608183

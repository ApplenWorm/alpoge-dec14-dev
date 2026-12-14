import P.M53067
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def v297605 (g r : ℕ) : w613553 (g + r) ⊕ w613553 (g + r) ≃ w613553 ((g + g) + (r + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((w573246 g r g r).sumCongr (w573246 g r g r))
def w070244 (s : Bool) (a : w613553 (g + r)) : w613553 ((g + g) + (r + r)) := v297605 g r (cond s (.inr a) (.inl a))
section
variable {R : Type}
def w582664 (s t : Bool) (Y : v460876 ((g + g) + (r + r)) R) : v460876 (g + r) R := Y.submatrix (w070244 s) (w070244 t)
def w810668 (Y : Bool → Bool → v460876 (g + r) R) : v460876 ((g + g) + (r + r)) R :=
  reindex (v297605 g r) (v297605 g r) (fromBlocks (Y false false) (Y false true) (Y true false) (Y true true))
theorem w267580 (s t : Bool) (Y : Bool → Bool → v460876 (g + r) R) : w582664 s t (w810668 Y) = Y s t := by
  ext a b; cases s <;> cases t <;> simp [w582664, w810668, w070244]
theorem w585479 {Y Z : v460876 ((g + g) + (r + r)) R} (h : ∀ s t, w582664 s t Y = w582664 s t Z) : Y = Z := by
  ext a b
  obtain ⟨a, rfl⟩ := (v297605 g r).surjective a
  obtain ⟨b, rfl⟩ := (v297605 g r).surjective b
  rcases a with a | a <;> rcases b with b | b
  exacts [congrFun (congrFun (h false false) a) b, congrFun (congrFun (h false true) a) b,
    congrFun (congrFun (h true false) a) b, congrFun (congrFun (h true true) a) b]
variable [CommRing R]
def v388347 (A : Bool → v460876 (g + r) R) : v460876 ((g + g) + (r + r)) R := w496204 (A false) (A true)
theorem w071019 (s t : Bool) (A : Bool → v460876 (g + r) R) : w582664 s t (v388347 A) = if s = t then A s else 0 :=
  w267580 s t fun s t => if s = t then A s else 0
theorem w759329 (s t : Bool) (Y Z : v460876 ((g + g) + (r + r)) R) :
    w582664 s t (Y * Z) = w582664 s false Y * w582664 false t Z + w582664 s true Y * w582664 true t Z := by
  ext a b
  simp only [w582664, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← (v297605 g r).sum_comp, Fintype.sum_sum_type]; rfl
theorem w796968 (s t : Bool) (A : Bool → v460876 (g + r) R) (Y) : w582664 s t (v388347 A * Y) = A s * w582664 s t Y := by
  rw [w759329, w071019, w071019]; cases s <;> simp
theorem w670100 (s t : Bool) (A : Bool → v460876 (g + r) R) (Y) : w582664 s t (Y * v388347 A) = w582664 s t Y * A t := by
  rw [w759329, w071019, w071019]; cases t <;> simp
def w264941 (s t : Bool) : v460876 ((g + g) + (r + r)) R →ₗ[R] v460876 (g + r) R := ⟨⟨w582664 s t, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem w403713 (s t : Bool) (Y Z : v460876 ((g + g) + (r + r)) R) : w582664 s t (Y - Z) = w582664 s t Y - w582664 s t Z := rfl
theorem w872051 (s t : Bool) (Y Z : v460876 ((g + g) + (r + r)) R) : w582664 s t (Y + Z) = w582664 s t Y + w582664 s t Z := rfl
theorem w501486 (s t : Bool) (c : R) (Y : v460876 ((g + g) + (r + r)) R) : w582664 s t (c • Y) = c • w582664 s t Y := rfl
theorem w212386 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A : Bool → v460876 (g + r) R) :
    (v388347 A).map f = v388347 fun j => (A j).map f := w585479 fun s t => by
  change (w582664 s t (v388347 A)).map f = _
  rw [w071019, w071019]; split_ifs
  · rfl
  · exact Matrix.map_zero f h
theorem w260192 : J (Fin ((g + g) + (r + r))) R = v388347 fun _ => J (Fin (g + r)) R := w585479 fun s t => by
  rw [w071019]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [w582664, w070244, v297605, J, one_apply]
theorem w862266 : v385319 (g + g) (r + r) R = v388347 fun _ => v385319 g r R := w585479 fun s t => by
  have h1 : ∀ a, w396367 (g + g) (r + r) R (w573246 g r g r (.inl a)) = w396367 g r R a := fun a => by
    induction a using Fin.addCases <;> simp [w573246, w396367]
  have h2 : ∀ a, w396367 (g + g) (r + r) R (w573246 g r g r (.inr a)) = w396367 g r R a := fun a => by
    induction a using Fin.addCases <;> simp [w573246, w396367]
  rw [w071019]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [w582664, w070244, v297605, v385319, diagonal_apply, h1, h2]
theorem w553254 {c : R} {Y : v460876 ((g + g) + (r + r)) R} : w642604 c Y ↔ ∀ s t,
    (w582664 t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * w582664 s t Y = 0 ∧
      w582664 s t Y * v385319 g r R = c • if s = t then v385319 g r R else 0 := by
  have e1 : ∀ s t, w582664 s t (Yᵀ * J _ R + J _ R * Y) = (w582664 t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * w582664 s t Y :=
    fun s t => by rw [w260192, w872051, w796968, w670100]; rfl
  have e2 : ∀ s t, w582664 s t (Y * v385319 _ _ R) = w582664 s t Y * v385319 g r R := fun s t => by rw [w862266, w670100]
  have w694113 : ∀ s t, w582664 s t (c • v385319 (g + g) (r + r) R) = c • if s = t then v385319 g r R else 0 := fun s t => by
    rw [w862266, w501486, w071019]
  exact ⟨fun h s t => ⟨by rw [← e1, h.1]; rfl, by rw [← e2, h.2, w694113]⟩,
    fun h => ⟨w585479 fun s t => by rw [e1, (h s t).1]; rfl, w585479 fun s t => by rw [e2, w694113, (h s t).2]⟩⟩
theorem w414830 {c : R} {A : Bool → v460876 (g + r) R} (h : ∀ j, w642604 c (A j)) : w642604 c (v388347 A) := w553254.2 fun s t => by
  by_cases e : s = t
  · subst e; simp only [w071019, if_true]; exact h s
  · simp [w071019, e, Ne.symm e]
theorem w642604.w582664 {c : R} {Y : v460876 ((g + g) + (r + r)) R} (h : w642604 c Y) (s : Bool) : w642604 c (w582664 s s Y) := by
  have := w553254.1 h s s
  rwa [if_pos rfl] at this
theorem w780664 : w642604 (-1 : R) (pp g r R - v385319 g r R) :=
  ⟨by rw [w238469, transpose_sub, w043010, w590894, mul_sub, w387719, w094199]; noncomm_ring, by rw [sub_mul, w349640, w369079]; simp⟩
end
theorem w196953.w750750 (F : w196953) {T : Bool → w300491 (g + r)} (h : ∀ j, T j ∈ w982834 g r) :
    w228578 (T false) (T true) ∈ w982834 (g + g) (r + r) ∧ w779923 (w228578 (T false) (T true)) = v388347 fun j => w779923 (T j) :=
  have k := (F.w021248 g r g r).1 (T false) (T true)
  ⟨k.1.2 ⟨h _, h _⟩, k.2.2 (k.1.2 ⟨h _, h _⟩)⟩
section
variable {G : Type} [Group G] {ρ : Bool → G →* w467740 (g + r)} {π : Bool → G →* w467740 g} {𝒯 : Set (Bool → w300491 (g + r))}
theorem w186667 (F : w196953) (M : w029817 ρ π 𝒯) {T T'} (h : T ∈ 𝒯) (h' : T' ∈ 𝒯) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G),
    ∀ Y, w155687 Y → ∀ s t, (w779923 (T s) - w779923 (T' s)) * w292559 ℂ (w582664 s t Y) - w292559 ℂ (w582664 s t Y) * (w779923 (T t) - w779923 (T' t)) =
      ∑ i, c i • (w154094 ℂ (ρ s (γ i)) * w292559 ℂ (w582664 s t Y) * w154094 ℂ (ρ t (γ i))⁻¹ - w292559 ℂ (w582664 s t Y)) := by
  obtain ⟨n, c, γ, k⟩ := M.mon T h T' h'
  refine ⟨n, c, γ, fun Y hY s t => ?_⟩
  have := congrArg (w264941 s t) (k Y hY)
  rw [map_sum, (F.w750750 (M.mem T h)).2, (F.w750750 (M.mem T' h')).2] at this
  refine .trans ?_ (this.trans (Finset.sum_congr rfl fun i _ => ?_))
  · change _ = w582664 s t _
    simp only [sub_mul, mul_sub, w403713, w796968, w670100]; rfl
  · change c i • w292559 ℂ (w582664 s t ((v388347 fun j => (ρ j (γ i)).1).map (Int.cast : ℤ → ℚ) * Y *
      (v388347 fun j => ((ρ j (γ i))⁻¹).1).map (Int.cast : ℤ → ℚ) - Y)) = _
    rw [w212386 _ Int.cast_zero, w212386 _ Int.cast_zero, w403713, w670100, w796968, w230349, w838420, w838420,
      ← w476561 (K := ℂ), ← w476561 (K := ℂ)]
    rfl

theorem w672810 (F : w196953) (M : w029817 ρ π 𝒯) {𝔲 : Sub r} (u : w886607 𝔲) {s} (hs : s ∈ 𝒯) :
    ∀ T ∈ 𝒯, w228282.w496948 (w659328 (ρ true) (w902915 𝔲 (s true))) (T true) := fun T hT => by
  have le : w659328 (ρ true) (w902915 𝔲 (s true)) ≤ w902915 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, w903492] at this
  have st : ∀ γ, ∀ A ∈ w659328 (ρ true) (w902915 𝔲 (s true)), w919917 ℚ (ρ true γ) A ∈ w659328 (ρ true) (w902915 𝔲 (s true)) :=
    fun γ A h δ => by rw [← w238173, ← map_mul]; exact h _
  have w456038 : ∀ T ∈ 𝒯, ∀ A ∈ w659328 (ρ true) (w902915 𝔲 (s true)), (w779923 (T true) - w779923 (s true)) * w292559 ℂ A -
      w292559 ℂ A * (w779923 (T true) - w779923 (s true)) ∈ w228282.v015092 (w659328 (ρ true) (w902915 𝔲 (s true))) := fun T hT A hA => by
    obtain ⟨n, c, γ, k⟩ := w186667 F M hT hs
    obtain ⟨d, hd⟩ := w294847.1 (w765809.1 (le hA)).2
    have := k (v388347 fun _ => A) (w294847.2 ⟨d, w414830 fun _ => hd⟩) true true
    rw [w071019, if_pos rfl] at this
    rw [this]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (w382815 hA))
    have := w382815 (st (γ i) A hA)
    rwa [w807792] at this
  refine ⟨M.mem T hT _, fun A hA => (w765809.1 (le hA)).2, fun A hA => ?_⟩
  have w475049 : w779923 (s true) * w292559 ℂ A - w292559 ℂ A * w779923 (s true) ∈ w228282.v015092 (w659328 (ρ true) (w902915 𝔲 (s true))) :=
    w971400.2 fun l γ => by
      rw [← w508148]
      refine w971400.1 ?_ l
      rw [w053835, ← w807792, ← (F.w280848 (M.mem s hs _) (M.w462907 true γ).1).2]
      convert add_mem (w121806 le (w456038 _ (M.w006465 γ s hs) _ (st γ A hA)))
        ((F.w831843 (F.w532563 (M.mem s hs _) u)).2.2 _ (hA γ)) using 1
      change _ = _ + (_ * w292559 ℂ _ - w292559 ℂ _ * _)
      noncomm_ring
  convert add_mem (w456038 T hT A hA) w475049 using 1
  change _ * w292559 ℂ _ - w292559 ℂ _ * _ = _
  noncomm_ring
end
theorem w255345 (F : w196953) : w753542 := fun _ _ _ _ ρ _ _ 𝔲 M u s hs => ⟨w659328 (ρ true) (w902915 𝔲 (s true)), fun _ => Iff.rfl,
  w672810 F M u hs, fun _ hT => F.w816948 (M.mem s hs _) u ⟨hT.1, w121806 (fun A h => by
    have := h 1
    rwa [map_one, w903492] at this) hT.2⟩, fun _ => F.w831031 (M.mem s hs _) u⟩

section
variable {A : Type} [Ring A] [Algebra ℂ A] {p q : A} (pp : p * p = p) (qq : q * q = q) (w837989 : p * q = 0) (qp : q * p = 0)
theorem w885962 {a b c : A} (h : a * b = c) (z : A) : a * (b * z) = c * z := by rw [← mul_assoc, h]
include pp qq w837989 qp
theorem w192072 {u D₁ D₂ : A} {c : ℂ} (w145165 : u * q = c • q) (pu : p * u = -(c • p)) (hu : u = u * p + q * u - q * u * p)
    (d₁ : D₁ * q = 0 ∧ p * D₁ = 0) (d₂ : D₂ * q = 0 ∧ p * D₂ = 0) {n : ℕ} (μ : Fin n → ℂ) (a a' b b' : Fin n → A)
    (h : ∀ i, (a i * q = q ∧ p * a i = p) ∧ (a' i * q = q ∧ p * a' i = p) ∧ (b i * q = q ∧ p * b i = p) ∧
      b' i * q = q ∧ p * b' i = p)
    (w206190 : D₁ * (p - q) - (p - q) * D₁ = ∑ i, μ i • (a i * (p - q) * a' i - (p - q)))
    (w209487 : D₂ * (p - q) - (p - q) * D₂ = ∑ i, μ i • (b i * (p - q) * b' i - (p - q)))
    (h21 : D₂ * (1 - p - q) - (1 - p - q) * D₁ = ∑ i, μ i • (b i * (1 - p - q) * a' i - (1 - p - q)))
    (h12 : D₁ * (p + q - 1) - (p + q - 1) * D₂ = ∑ i, μ i • (a i * (p + q - 1) * b' i - (p + q - 1))) :
    (D₂ - D₁) * u - u * (D₂ - D₁) = ∑ i, μ i • (b i * a' i * u * (a i * b' i) - u) := by
  have e1 : (D₂ - D₁) * (u * p + q * u - q * u * p) - (u * p + q * u - q * u * p) * (D₂ - D₁) =
      (D₂ * (1 - p - q) - (1 - p - q) * D₁) * (u * p) - q * u * (D₁ * (p + q - 1) - (p + q - 1) * D₂)
      - c • (D₂ * (p - q) - (p - q) * D₂) - c • (D₁ * (p - q) - (p - q) * D₁)
      + q * u * (D₁ * (p - q) - (p - q) * D₁) - (D₁ * (p - q) - (p - q) * D₁) * (u * p) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, w837989, qp, w145165, pu, w885962 pp, w885962 qq,
      w885962 w837989, w885962 qp, w885962 w145165, w885962 pu, d₁.1, d₁.2, d₂.1, d₂.2, w885962 d₁.1, w885962 d₁.2, w885962 d₂.1, w885962 d₂.2, mul_zero,
      zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [← hu, w206190, w209487, h21, h12] at e1
  rw [e1]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, w560602⟩, ⟨w531508, w142267⟩, a7, w955566⟩ := h i
  conv_rhs => rw [hu]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, w837989, qp, w145165, pu, w885962 pp, w885962 qq,
    w885962 w837989, w885962 qp, w885962 w145165, w885962 pu, a1, a2, a3, w560602, w531508, w142267, a7, w955566, w885962 a1, w885962 a2, w885962 a3, w885962 w560602, w885962 w531508, w885962 w142267,
    w885962 a7, w885962 w955566, mul_zero, zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  module
theorem w099247 {y w : A} (w659559 : y * q = 0) (w978985 : p * y = 0) (hy : y = y * p + q * y - q * y * p) (w619114 : w * q = -q)
    (w857491 : p * w = p) (hw : w = w * p + q * w - q * w * p) :
    (2 : ℂ) • y = (3 : ℂ) • (y * w - w * y) - ((y * w - w * y) * w - w * (y * w - w * y)) := by
  rw [hy, hw]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pp, qq, w837989, qp, w659559, w978985, w619114, w857491, w885962 pp, w885962 qq,
    w885962 w837989, w885962 qp, w885962 w659559, w885962 w978985, w885962 w619114, w885962 w857491, mul_zero, zero_mul, mul_neg, neg_mul]
  module
end
def w305029 (R : Type) [CommRing R] : v460876 (g + r) R →ₗ[R] v460876 g R := ⟨⟨w769232, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem w730766 {γ δ : w467740 (g + r)} {γ₀ δ₀ : w467740 g} (h : w419489 γ) (k : w419489 δ) (e : γ₀.1 = w769232 γ.1) (f : δ₀.1 = w769232 δ.1) :
    (γ₀ * δ₀).1 = w769232 (γ * δ).1 := by
  have z : w154094 ℤ δ = δ.1 := by ext; simp [w154094]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, e, f,
    w350752 (X := 1) (Y := 1) (by rw [w257371.1 h, mul_one]) (by rw [← z, w596382 k, one_mul])]
theorem w619282 {𝔥 : Lie (g + r)} {w : v460876 (g + r) ℚ} (hw : w ∈ 𝔥) (w247127 : w642604 (-1) w) (w187560 : w769232 w = 0) {y : v460876 (g + r) ℂ}
    (w223984 : w642604 0 y) (y2 : w769232 y = 0) (k : y * w292559 ℂ w - w292559 ℂ w * y ∈ w228282.v015092 𝔥) : y ∈ w228282.v015092 𝔥 := by
  have w850106 := w247127.w292559 (K := ℂ)
  refine (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_
  rw [w099247 (w529629 g r ℂ) (w369079 g r ℂ) (w349640 g r ℂ) (w252972 g r ℂ) (by simpa using w223984.2) (by simpa using w223984.p) (w093053 w223984 y2)
    (by simpa using w850106.2) (by simpa using w850106.p) (w093053 w850106 (by change w292559 ℂ (w769232 w) = 0; rw [w187560, w884746]))]
  exact sub_mem (Submodule.smul_mem _ _ k) (w267521 (fun _ a _ b => w922871 a b) _ k _ (w382815 hw))

theorem w301269 (F : w196953) : w811198 := fun g r G _ ρ π 𝒯 𝔲 b M u hb cl s hs w391106 T hT => by
  have ms' := M.mem s hs true
  have hP := fun j γ => (M.w462907 j γ).1
  have key : ∀ T' ∈ 𝒯, w779923 (T true) - w779923 (T' true) - (w779923 (T false) - w779923 (T' false)) ∈ w228282.v015092 (w902915 𝔲 (s true)) := by
    intro T' hT'
    have d : ∀ j, w642604 0 (w779923 (T j) - w779923 (T' j)) := fun j => by
      simpa using (F.w945403 (M.mem T hT j)).v121055 (F.w945403 (M.mem T' hT' j))
    have x1 : w642604 0 (w779923 (T true) - w779923 (T' true) - (w779923 (T false) - w779923 (T' false))) := by simpa using (d true).v121055 (d false)
    have w838305 : w769232 (w779923 (T true) - w779923 (T' true) - (w779923 (T false) - w779923 (T' false))) =
        v708981 (w040329 (v918804 (T true)) - w040329 (v918804 (T' true)) - (w040329 (v918804 (T false)) - w040329 (v918804 (T' false)))) := by
      simp only [w392626, w199307, F.w719554 (M.mem T hT _), F.w719554 (M.mem T' hT' _)]
    have s1 : ∀ y ∈ w902915 𝔲 (s true), w769232 y = 0 → (w779923 (T true) - w779923 (T' true) - (w779923 (T false) - w779923 (T' false))) * w292559 ℂ y -
        w292559 ℂ y * (w779923 (T true) - w779923 (T' true) - (w779923 (T false) - w779923 (T' false))) ∈ w228282.v015092 (w902915 𝔲 (s true)) := by
      intro y hy w253539
      obtain ⟨c, hc⟩ := w294847.1 (w765809.1 hy).2
      obtain ⟨n, μ, γ, k⟩ := w186667 F M hT hT'
      have w456038 := k (v388347 fun _ => pp g r ℚ - v385319 g r ℚ) (w294847.2 ⟨_, w414830 fun _ => w780664⟩)
      have w475049 := k (w810668 fun s t => cond s (cond t 0 (1 - pp g r ℚ - v385319 g r ℚ)) (cond t (pp g r ℚ + v385319 g r ℚ - 1) 0))
        (w294847.2 ⟨0, w553254.2 fun s t => by
          cases s <;> cases t <;>
            simp [w267580, w043010, w590894, sub_mul, add_mul, mul_sub, mul_add, w387719, w094199, w349640, w369079] <;> abel⟩)
      have w206190 := w456038 false false
      have w209487 := w456038 true true
      have h21 := w475049 true false
      have h12 := w475049 false true
      simp only [w071019, w267580, if_true, cond_true, cond_false, w230349, w683034, w911321, w863807, w678179] at w206190 w209487 h21 h12
      have c' := hc.w292559 (K := ℂ)
      rw [w192072 (w529629 g r ℂ) (w369079 g r ℂ) (w349640 g r ℂ) (w252972 g r ℂ) c'.2 c'.p
        (w093053 c' (by change w292559 ℂ (w769232 y) = 0; rw [w253539, w884746])) ⟨by simpa using (d false).2, by simpa using (d false).p⟩
        ⟨by simpa using (d true).2, by simpa using (d true).p⟩ μ _ _ _ _ (fun i => ⟨⟨w862482 (hP _ _), w596382 (hP _ _)⟩,
          ⟨w862482 (w208700 (hP _ _)), w596382 (w208700 (hP _ _))⟩, ⟨w862482 (hP _ _), w596382 (hP _ _)⟩,
          w862482 (w208700 (hP _ _)), w596382 (w208700 (hP _ _))⟩) w206190 w209487 h21 h12]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (w382815 hy))
      have := (w117261 (w391106 (γ i)) _).1 (w382815 hy)
      rwa [w919917, _root_.mul_inv_rev, inv_inv, w192163, w192163] at this
    have w450000 := M.pure.key false true (w328107 (π true) (π false) Set.univ 1)
      (fun γ => w469956 (Submonoid.subset_closure trivial)) _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ _ (w696644 w585817)
    rw [w957317, w775884, mul_one, one_mul, ← w670152] at w450000
    obtain ⟨w, w579066, w247127, w187560⟩ := F.w100141 ms'
    have hw : w ∈ w902915 𝔲 (s true) := F.w625678 ms' u ((le_sup_left : w228282.v804134 _ ≤ w240665 𝔲 _) w579066)
    generalize w779923 (T true) - w779923 (T' true) - (w779923 (T false) - w779923 (T' false)) = x at *
    generalize w040329 (v918804 (T true)) - w040329 (v918804 (T' true)) - (w040329 (v918804 (T false)) - w040329 (v918804 (T' false))) = x₀ at *
    have w624511 : ∀ A ∈ w902915 𝔲 (s true), x * w292559 ℂ A - w292559 ℂ A * x ∈ w228282.v015092 (w902915 𝔲 (s true)) := fun A hA => by
      obtain ⟨c, hc⟩ := w294847.1 (w765809.1 hA).2
      have c' := hc.w292559 (K := ℂ)
      have s2 : v987712 (w411305 x₀) (w292559 ℝ (w769232 A)) ∈ w821985 ℝ ((w902915 𝔲 (s true)).toSubmodule.map (w305029 ℚ)) :=
        w237358 ⟨⟨fun y => v987712 y (w292559 ℝ (w769232 A)), fun _ _ => w311449 _ _ _⟩, fun _ _ => v501751 _ _ _⟩ _ (by
          rintro _ ⟨γ, -, rfl⟩
          change v987712 (Matrix.map (w416691 _ * 1 * w416691 _) _) _ ∈ _
          rw [mul_one, ← w027128, w174126, ← w807792, ← w165835 hc (w698765 (hP true γ) (w208700 (hP false γ)))
            (w730766 (hP _ _) (w208700 (hP _ _)) (M.w462907 _ _).2 (by simpa only [map_inv] using (M.w462907 false γ⁻¹).2))]
          exact w756336 ⟨_, (w998303 (w391106 γ) A).1 hA, rfl⟩) _ w450000
      rw [w868788, ← w085446, w199307, w203413, w203413, w787072, ← w838305] at s2
      obtain ⟨A', a1, a2⟩ : _ ∈ (w228282.v015092 (w902915 𝔲 (s true))).map (w305029 ℂ) :=
        w983115 LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, w382815 hB, rfl⟩) _ s2
      obtain ⟨e, he⟩ := w109350 (fun _ h => (w765809.1 h).2) a1
      have a3 := add_mem a1 (Submodule.smul_mem _ e (w382815 hw))
      have w850106 := w247127.w292559 (K := ℂ)
      have := w619282 hw w247127 w187560 (y := x * w292559 ℂ A - w292559 ℂ A * x - (A' + e • w292559 ℂ w))
        (by simpa using (x1.w059037 c').v121055 (he.add (w850106.smul e)))
        (by rw [w392626, w392626, w558366, w234853, w987482 x1 c', w987482 c' x1, show w769232 A' = _ from a2,
              show w769232 (w292559 ℂ w) = w292559 ℂ (w769232 w) from rfl, w187560, w884746, smul_zero, add_zero]; exact sub_self _)
        (by
          have w747348 := s1 _ (w922871 hA hw) (by rw [w392626, w987482 hc w247127, w987482 w247127 hc, w187560]; simp)
          have w583709 := w267521 (fun _ a _ b => w922871 a b) _ (s1 w hw w187560) _ (w382815 hA)
          have w462446 := w267521 (fun _ a _ b => w922871 a b) _ a3 _ (w382815 hw)
          rw [w230349, w838420, w838420] at w747348
          convert sub_mem (add_mem w747348 w583709) w462446 using 1
          generalize A' + e • w292559 ℂ w = B
          noncomm_ring)
      simpa using add_mem this a3
    exact w971400.2 fun l => F.w831031 ms' u (w294847.2 ⟨_, x1.w222759 l⟩) (w960584.2 fun A hA => by
      have := w971400.1 (w624511 A hA) l
      rwa [w862172, w978221, w944517] at this)
  have cc : ∀ j, ContinuousOn (fun τ : Bool → w300491 (g + r) => w779923 (τ j)) {τ | ∀ j, τ j ∈ w982834 g r} := fun j =>
    F.w375688.comp (continuous_apply j).continuousOn fun τ h => h j
  have := ((((continuousOn_const.sub (cc true)).sub (continuousOn_const.sub (cc false))) (fun _ => b)
    fun _ => hb).mono M.mem).mem_closure cl key
  rw [(w228282.v015092 _).closed_of_finiteDimensional.closure_eq] at this
  simpa using this

end w228282.w642562.G

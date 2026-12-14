import P.M26472
import P.M91825
import P.M64916

set_option autoImplicit false
noncomputable section
namespace w837530.v795985
open Matrix Complex w581521 w581521.L w175273 w175273.S Set w810138.F
open w175273.v071449 (v885041 w603365 w632472 w822690 w130554 w262235 w407332 w147126 w232222)
open w228282 (w221971)
open v805736.w446365 (w844588 w253824)

section
variable {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} {w467740 w599178 : Set A → Prop} {c : ℕ}
theorem w241738 (cl : ∀ W, v556251 X 𝓖 W → v556251 X 𝓕 W) {W} (w : w989219 X 𝓕 W) :
    ∃ W', w989219 X 𝓖 W' ∧ W ⊆ W' ∧ ∀ Z, v556251 X 𝓖 Z → W ⊆ Z → W' ⊆ Z := by
  have k : ∀ Z, v556251 X 𝓖 Z → W ⊆ Z → {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} ⊆ Z := by
    rintro _ ⟨T, t, rfl⟩ s x m
    exact ⟨m.1, fun f u => m.2 f ⟨t u, fun y v => (s v).2 f u⟩⟩
  have s : W ⊆ {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} := fun x m => ⟨w253824 w.1 m, fun f u => u.2 x m⟩
  exact ⟨_, ⟨⟨_, fun _ u => u.1, rfl⟩, w.2.1.mono s, fun Y Z y z u =>
    (w.2.2 Y Z (cl Y y) (cl Z z) (s.trans u)).imp (k Y y) (k Z z)⟩, s, k⟩
theorem w193118 (cl : ∀ W, v556251 X 𝓖 W → v556251 X 𝓕 W) (w582664 : ∀ W, w989219 X 𝓖 W → w989219 X 𝓕 W)
    (w293545 : ∀ W, w989219 X 𝓖 W → dim X 𝓕 W = dim X 𝓖 W + c ∧ BddAbove (v043199 X 𝓕 W)) (top : w599178 X)
    (s1 : ∀ S, w599178 S → w467740 S ∧ w989219 X 𝓖 S) (s2 : ∀ S W, w467740 S → w989219 X 𝓖 W → W ⊆ S → w599178 S) {V W} (v : v556251 X 𝓖 V)
    (o : w061664 X 𝓖 w599178 V W) : w061664 X 𝓕 w467740 V W := by
  have sd : ∀ Y Y', W ⊆ Y → Y ⊆ Y' → Y' ⊆ X → (∀ Z, v556251 X 𝓖 Z → Y ⊆ Z → Y' ⊆ Z) →
      sInf {n | ∃ S, w467740 S ∧ Y ⊆ S ∧ dim X 𝓕 S = n} = sInf {n | ∃ S, w599178 S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n} + c := fun Y Y' a b x k => by
    obtain ⟨S, p, q, e⟩ := Nat.sInf_mem (s := {n | ∃ S, w599178 S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n}) ⟨_, X, top, x, rfl⟩
    obtain ⟨S', p', q', e'⟩ := Nat.sInf_mem (s := {n | ∃ S, w467740 S ∧ Y ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, X, (s1 X top).1, b.trans x, rfl⟩
    have t := s2 S' W p' o.1 (a.trans q')
    refine le_antisymm (Nat.sInf_le ⟨S, (s1 S p).1, b.trans q, by rw [(w293545 S (s1 S p).2).1, e]⟩) ?_
    rw [← e', (w293545 S' (s1 S' t).2).1]
    refine Nat.add_le_add_right (Nat.sInf_le ?_) c
    exact ⟨S', t, k S' (s1 S' t).2.1 q', rfl⟩
  refine ⟨w582664 W o.1, o.2.1, fun W' w l m => ?_⟩
  obtain ⟨W'', u1, w780697, w991243⟩ := w241738 cl w
  have := o.2.2 W'' u1 (l.trans_subset w780697) (w991243 V v m)
  have d : dim X 𝓕 W' ≤ dim X 𝓕 W'' := csSup_le_csSup' (w293545 _ u1).2 (v805736.w446365.w161232 w780697)
  unfold w810138.F.w316019 at this ⊢
  rw [sd W W subset_rfl subset_rfl (w253824 o.1.1) fun _ _ => id, sd W' W'' l.1 w780697 (w253824 u1.1) w991243, (w293545 W o.1).1]
  rw [(w293545 _ u1).1] at d
  omega
end

variable {n k δ : ℕ} {D : w194980 n} {μ₀ μ s : w295602 n ℂ} {Γ : Subgroup (w473129 n)} {W Y Z S : Set (w295602 n ℂ)} {F : w295602 n ℂ → ℂ}
  {σ : Finset (w295602 n ℚ)} {f : w295602 n ℚ → w175273.w196953 D μ₀ → ℂ} {B : w175273.w196953 D μ₀}
abbrev w259060 (D : w194980 n) : Submodule ℂ (w295602 n ℂ) := w228282.w534672 ℂ (D.u : Set (w295602 n ℚ))
def w255345 (D : w194980 n) (μ₀ : w295602 n ℂ) (Z : Set (w295602 n ℂ)) : Set (w295602 n ℂ) := {μ ∈ w175273.v202846 D μ₀ | ∀ s ∈ w259060 D, v885041 D (-s) *ᵥ μ ∈ Z}
theorem w644938 : w255345 D μ₀ Z ⊆ Z := fun μ m => by simpa [w603365] using m.2 0 (zero_mem _)
theorem w443204 (w : W ⊆ w175273.v202846 D μ₀) (h : v568754.w032288 D W) (l : W ⊆ Z) : W ⊆ w255345 D μ₀ Z :=
  fun μ m => ⟨w m, fun _ u => l (h _ (neg_mem u) μ m)⟩
theorem w967448 (m : μ ∈ w175273.v202846 D μ₀) (h : μ ∉ w255345 D μ₀ Z) : ∃ s ∈ w259060 D, v885041 D (-s) *ᵥ μ ∉ Z := by
  by_contra! h'; exact h ⟨m, h'⟩
theorem v795964 {χ} {f : w175273.w196953 D μ₀ → ℂ} (h : w175273.w232148 D.v906890 μ₀ Γ k χ f) : w175273.w232148 D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem w641216 (h : v468098 D μ₀ Γ δ Z) : v468098 D.v906890 μ₀ Γ δ Z := h.imp fun _ t => ⟨fun _ y =>
  let ⟨k, l, σ, f, p, q⟩ := t.1 y
  ⟨k, l, σ, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1.1, (p χ o).2.1.2, (p χ o).2.1.3, (p χ o).2.1.4, (p χ o).2.1.5⟩, fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, t.2⟩
theorem v388347 (h : μ ∈ w175273.w715738 D) (u : s ∈ G D ℂ 2) : ad D.L ℂ s *ᵥ μ = s := by
  obtain ⟨J, v, t, h, w573381, ht, rfl⟩ := h
  have v1 : v337716 v ∈ G D ℂ 1 := w147126 w573381
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal =
      1 + ad D.L ℂ (v337716 v) + (2 : ℂ)⁻¹ • (ad D.L ℂ (v337716 v) * ad D.L ℂ (v337716 v)) := by
    have a : ofRealHom.mapMatrix (ad D.L ℝ v) = ad D.L ℂ (v337716 v) := w175273.S.w600122 ofRealHom v
    show ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, w687205, map_pow, a, pow_two]
  have z : ∀ x, ad D.L ℂ s *ᵥ ad D.L ℂ (v337716 v) *ᵥ x = 0 := fun x => by
    rw [v511422, w156768 u v1, w611040, zero_mulVec, w928704 v1 (w407332 u x), add_zero]
  have j : ad D.L ℂ s *ᵥ v337716 J = 0 := by
    have : ∀ x ∈ G D ℝ 2, ad D.L ℂ (v337716 J) *ᵥ v337716 x = 0 := fun x m => by
      have := congrArg (fun y : w295602 n ℝ => ofRealHom ∘ y) (h.2.2.2 x m)
      simp only [v568754.w045393, v568754.w600122] at this
      exact this.trans (funext fun _ => ofReal_zero)
    obtain ⟨p, p1, q, w087246, rfl⟩ := w175273.v071449.w889286 u
    rw [w605519, mulVec_add, mulVec_smul, this p p1, this q w087246, smul_zero, add_zero, neg_zero]
  rw [e, show (fun i => -I * J i - D.w i / 2 : w295602 n ℂ) = (-I) • v337716 J - (2 : ℂ)⁻¹ • v508012 ℂ D.w from funext fun i => by
    simp [v337716, w175273.v508012, div_eq_inv_mul], ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, w612142 u (w407332 ht _), add_zero, add_mulVec,
    add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, z, z, smul_zero, add_zero, add_zero,
    mulVec_sub, mulVec_smul, mulVec_smul, j, w212288 u]
  simp [smul_smul]
theorem w770869 (aut : w175273.w781405) (p : μ₀ ∈ w175273.w715738 D) (h : w175273.w733592 D μ₀ Γ S) : w175273.w733592 D.v906890 μ₀ Γ S :=
  (v568754.w267783 (D := D.v906890) aut p).2 (((v568754.w267783 aut p).1 h).imp fun _ u => ⟨⟨u.1.1, bot_le⟩, u.2⟩)
theorem w416887 (aut : w175273.w781405) (p : μ₀ ∈ w175273.w715738 D) (a : w175273.v724242 D μ₀ Γ) (h : w175273.w733592 D.v906890 μ₀ Γ S) (w : v568754.w032288 D W) (m : μ ∈ W)
    (d : μ ∈ w175273.v202846 D μ₀) (l : W ⊆ S) : w175273.w733592 D μ₀ Γ S := by
  obtain ⟨U, u, t, rfl⟩ := (v568754.w267783 (D := D.v906890) aut p).1 h
  refine (v568754.w267783 aut p).2 ⟨U, ⟨u.1, fun x v => ?_⟩, t, rfl⟩
  have x1 : v508012 ℂ x ∈ w259060 D := Submodule.subset_span ⟨x, v, rfl⟩
  choose γ g y w223984 y2 using fun t : ℂ => l (w _ (Submodule.smul_mem _ t x1) μ m)
  have : Countable (w473129 n) := Function.Injective.countable (β := Fin n → Fin n → ℤ) (Units.val_injective (α := w427199 n ℤ))
  have : Uncountable ℂ := ofReal_injective.uncountable
  obtain ⟨t, t', e, ne⟩ := Function.not_injective_iff.1 (not_injective_uncountable_countable γ)
  have e2 : (t - t') • v508012 ℂ x = y t - y t' := by
    have k : ∀ t, v568754.ac (γ t) (y t) = μ + t • v508012 ℂ x := fun t => by
      rw [← y2, add_mulVec, one_mulVec, v388347 (connectedComponentIn_subset _ _ d) (w262235 (Submodule.smul_mem _ t x1))]
    have f := v568754.w509195.v062926 (a.1 _ (inv_mem (g t))) (w262235 x1)
    rw [← v568754.w983805 (γ t) (y t), ← v568754.w983805 (γ t') (y t'), k, k, ← e, v568754.ac, v568754.ac, ← mulVec_sub, add_sub_add_left_eq_sub,
      ← sub_smul, mulVec_smul, f]
  have w838305 : v508012 ℂ x ∈ w228282.w534672 ℂ (U : Set (w295602 n ℚ)) :=
    (Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 (e2 ▸ sub_mem (w223984 t).2 (w223984 t').2)
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have := w395428.1 w838305 φ
  rwa [show φ ∘ v508012 ℂ x = x from funext fun i => LinearMap.congr_fun hφ (x i)] at this

variable (c : w632472 D μ₀)
include c
theorem shift (p : ∀ χ ∈ σ, w175273.w232148 D μ₀ Γ k χ (f χ)) (q : ∀ μ B, w175273.w012146 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (y : w175273.w012146 D μ₀ μ B) (u : s ∈ w259060 D) : F (v885041 D (-s) *ᵥ μ) = 0 ↔ ∑ χ ∈ σ, w221971 (v508012 ℂ χ ⬝ᵥ s) * f χ B = 0 :=
  (q _ _ (c.w665059 (w262235 u) y)).trans (Eq.to_iff (congrArg (· = 0) (Finset.sum_congr rfl fun χ v => (p χ v).index s (w262235 u) _ _ y)))
theorem split (p : ∀ χ ∈ σ, w175273.w232148 D μ₀ Γ k χ (f χ)) (q : ∀ μ B, w175273.w012146 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (m : μ ∈ w175273.v202846 D μ₀) (u : s ∈ w259060 D) (ne : F (v885041 D (-s) *ᵥ μ) ≠ 0) : ∃ σ' ⊆ σ, (∀ χ ∈ σ', ∀ χ' ∈ σ', w822690 D χ χ') ∧
      ∃ Φ : w295602 n ℂ → ℂ, (∀ μ B, w175273.w012146 D μ₀ μ B → (Φ μ = 0 ↔ ∑ χ ∈ σ', f χ B = 0)) ∧ Φ μ ≠ 0 ∧
        ∀ μ' ∈ w175273.v202846 D μ₀, (∀ s ∈ w259060 D, F (v885041 D (-s) *ᵥ μ') = 0) → Φ μ' = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : w295602 n ℚ → Multiplicative (w259060 D) →* ℂ, ∀ χ s, ψ χ s = w221971 (v508012 ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => w221971 (v508012 ℂ χ ⬝ᵥ s.toAdd.1), by simp [w221971]⟩, fun s t => by simp [w232222]⟩, fun _ _ => rfl⟩
  have w942729 : ∀ (t : Multiplicative (w259060 D)) B, ∑ χ ∈ σ, w221971 (v508012 ℂ χ ⬝ᵥ t.toAdd.1) * f χ B =
      ∑ j ∈ σ.image ψ, (∑ χ ∈ σ with ψ χ = j, f χ B) * j t := fun t B => by
    rw [← Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ v => by rw [← (Finset.mem_filter.1 v).2, hψ, mul_comm]
  obtain ⟨B, y⟩ := c.ex μ m
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((w942729 (.ofAdd ⟨s, u⟩) B).symm.trans_ne (mt (shift c p q y u).2 ne))
  have w412269 : ∀ χ ∈ σ.filter (ψ · = j), ∀ χ' ∈ σ.filter (ψ · = j), w822690 D χ χ' := fun χ v χ' v' => w130554 fun s u =>
    (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by rw [(Finset.mem_filter.1 v).2.trans (Finset.mem_filter.1 v').2.symm, hψ]; rfl)
  obtain ⟨χ₁, w802905, e1⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, -, a2⟩ := c.w382262 (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = j, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, w412269 χ v χ₁ (Finset.mem_filter.2 ⟨w802905, e1⟩)⟩)
  simp only [Finset.sum_apply] at a2
  refine ⟨_, Finset.filter_subset _ _, w412269, Φ, a2, mt (a2 μ B y).1 (left_ne_zero_of_mul ne), fun μ' m' z => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' m'
  refine (a2 μ' B' y').2 (linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B')
    (funext fun t => ?_) _ o)
  rw [Finset.sum_apply]
  exact (w942729 t B').symm.trans ((shift c p q y' t.toAdd.2).1 (z _ t.toAdd.2))
theorem w045479 (h : v556251 (w175273.v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ) Z) : v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) (w255345 D μ₀ Z) :=
  w844588.2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := w967448 m z
    obtain ⟨F, ⟨k, σ, f, p, q⟩, w583709, w462446⟩ := (w844588.1 h).2 _ (c.w821175 μ m _ (neg_mem (w262235 u))) t
    obtain ⟨σ', l, w412269, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => v795964 (p χ v).1) q m u w583709
    exact ⟨Φ, ⟨k, σ', f, fun χ v => ⟨v795964 (p χ (l v)).1, w412269 χ v⟩, a1⟩, a2, fun μ' m' => a3 μ' m'.1 fun s u => w462446 _ (m'.2 s u)⟩⟩
theorem w402700 (h : v468098 D.v906890 μ₀ Γ δ Z) : v468098 D μ₀ Γ δ (w255345 D μ₀ Z) :=
  (w844588 (X := w175273.v202846 D μ₀) (𝓕 := w281062 D μ₀ Γ δ)).2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := w967448 m z
    obtain ⟨F, ⟨k, kl, σ, f, p, q⟩, w583709, w462446⟩ := ((w844588 (X := w175273.v202846 D μ₀) (𝓕 := w281062 D.v906890 μ₀ Γ δ)).1 h).2 _
      (c.w821175 μ m _ (neg_mem (w262235 u))) t
    obtain ⟨σ', l, w412269, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => v795964 (p χ v).2.1) q m u w583709
    exact ⟨Φ, ⟨k, kl, σ', f, fun χ v => ⟨(p χ (l v)).1, v795964 (p χ (l v)).2.1, w412269 χ v⟩, a1⟩, a2,
      fun μ' m' => a3 μ' m'.1 fun s u => w462446 _ (m'.2 s u)⟩⟩
theorem w258649 (y : v556251 (w175273.v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ) Y) (z : v556251 (w175273.v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ) Z)
    (m : μ ∈ w255345 D μ₀ (Y ∪ Z)) : μ ∈ w255345 D μ₀ Y ∪ w255345 D μ₀ Z := by
  by_contra h
  obtain ⟨s, u, t⟩ := w967448 m.1 (mt Or.inl h)
  obtain ⟨s', u', t'⟩ := w967448 m.1 (mt Or.inr h)
  obtain ⟨B, b⟩ := c.ex μ m.1
  have L : ∀ t : ℂ, s + t • (s' - s) ∈ w259060 D := fun t => add_mem u (Submodule.smul_mem _ t (sub_mem u' u))
  have k : ∀ {Y}, v556251 (w175273.v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ) Y → ∀ t₀ : ℂ, v885041 D (-(s + t₀ • (s' - s))) *ᵥ μ ∉ Y → ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ univ ∧ φ t₀ ≠ 0 ∧ ∀ t, v885041 D (-(s + t • (s' - s))) *ᵥ μ ∈ Y → φ t = 0 := fun y t₀ n => by
    obtain ⟨F, ⟨k, σ, f, p, q⟩, w583709, w462446⟩ := (w844588.1 y).2 _ (c.w821175 μ m.1 _ (neg_mem (w262235 (L t₀)))) n
    have sh := fun t => shift (D := D) c (f := f) (fun χ v => v795964 (p χ v).1) q b (L t)
    refine ⟨fun t => ∑ χ ∈ σ, w221971 (v508012 ℂ χ ⬝ᵥ (s + t • (s' - s))) * f χ B, fun t _ => Differentiable.analyticAt ?_ t,
      mt (sh t₀).2 w583709, fun t v => (sh t).1 (w462446 _ v)⟩
    simp only [w221971, dotProduct_add, dotProduct_smul, smul_eq_mul]
    fun_prop
  obtain ⟨φ, a1, a2, a3⟩ := k y 0 (by rwa [zero_smul, add_zero])
  obtain ⟨φ', w747348, w583709, w462446⟩ := k z 1 (by rwa [one_smul, add_sub_cancel])
  rcases a1.eq_zero_or_eq_zero_of_mul_eq_zero w747348 (fun t _ => mul_eq_zero.2 ((m.2 _ (L t)).imp (a3 t) (w462446 t))) isPreconnected_univ
    with o | o
  exacts [a2 (o 0 trivial), w583709 (o 1 trivial)]
theorem w635750 (a : w175273.v724242 D μ₀ Γ) (w : w989219 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) W) :
    w989219 (w175273.v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ) W :=
  have h := (c.w465068 a W).1 w.1
  ⟨h.1, w.2.1, fun _ _ y z l => (w.2.2 _ _ (w045479 c y) (w045479 c z) fun _ m =>
    w258649 c y z (w443204 (w253824 w.1) (v568754.w004102 h.2) l m)).imp (·.trans w644938) (·.trans w644938)⟩

end w837530.v795985

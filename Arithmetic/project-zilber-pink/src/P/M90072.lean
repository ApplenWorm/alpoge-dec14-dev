import P.M62121
import P.M49144
import P.M24189
import P.M23627

set_option autoImplicit false
noncomputable section
namespace w581521.G.w438850
open Matrix w581521.L w581521.w406886 MvPolynomial
variable {D : w063846} {U : w508236 D.n}

variable (D U) in
def nz : w508236 D.n := ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin
theorem w537966 {x : w295602 D.n ℚ} : x ∈ nz D U ↔ ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U := by
  simp only [nz, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun u _ => by rw [w605519, neg_mem_iff]
theorem w154952 {y : w295602 D.n ℝ} : y ∈ w398963 (nz D U) ↔ ∀ u ∈ U, ad D.L ℝ y *ᵥ w729349 u ∈ w398963 U := by
  simp only [L.w990276, w537966, w194913]
  exact ⟨fun h u a φ => h φ u a, fun h φ u a => h u a φ⟩
variable (D U) in
def w779923 : w508236 (D.n + D.n) := ((nz D U).comap (LinearMap.fst ℚ _ _) ⊓ U.comap (LinearMap.snd ℚ _ _ - LinearMap.fst ℚ _ _)).map (w900012 ℚ)
theorem w357954 {a b : w295602 D.n ℚ} : w426023 a b ∈ w779923 D U ↔ a ∈ nz D U ∧ b - a ∈ U :=
  ⟨fun ⟨p, h, e⟩ => by
    obtain ⟨rfl, rfl⟩ := (w584070 p.1 a p.2 b).1 e
    exact h, fun h => ⟨(a, b), h, rfl⟩⟩
theorem w953947 {a b : w295602 D.n ℝ} : w426023 a b ∈ w398963 (w779923 D U) ↔ a ∈ w398963 (nz D U) ∧ b - a ∈ w398963 U := by
  have e : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ w426023 a b = w426023 (φ ∘ a) (φ ∘ b) := fun φ => w626122 a b φ
  have e' : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (b - a) = φ ∘ b - φ ∘ a := fun φ => funext fun i => φ.map_sub _ _
  simp only [L.w990276, e, e', w357954, forall_and]
theorem w448492 (h : D.Sub U) : (w184345 D D).Sub (w779923 D U) := fun x hx z hz => by
  obtain ⟨a, b, rfl⟩ := w133794 (n := D.n) (n' := D.n) x
  obtain ⟨a', b', rfl⟩ := w133794 (n := D.n) (n' := D.n) z
  obtain ⟨c, d⟩ := w357954.1 hx
  obtain ⟨c', d'⟩ := w357954.1 hz
  have e : ad (w066048 D.L D.L) ℚ (w426023 a b) *ᵥ w426023 a' b' = w426023 (ad D.L ℚ a *ᵥ a') (ad D.L ℚ b *ᵥ b') := by rw [w091808, w150287]
  refine e.symm ▸ w357954.2 ⟨w537966.2 fun u hu => ?_, ?_⟩
  · rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (w537966.1 c _ (w537966.1 c' u hu)) (w537966.1 c' _ (w537966.1 c u hu))
  · have : ad D.L ℚ b *ᵥ b' - ad D.L ℚ a *ᵥ a' =
        ad D.L ℚ (b - a) *ᵥ (b' - a') + ad D.L ℚ a *ᵥ (b' - a') - ad D.L ℚ a' *ᵥ (b - a) := by
      rw [w605519 a', w550753]
      simp only [sub_mulVec, mulVec_sub]
      abel
    rw [this]
    exact sub_mem (add_mem (h _ d _ d') (w537966.1 c _ d')) (w537966.1 c' _ d)
theorem w868563 {y a b : w295602 D.n ℝ} (h : D.w496948 U y) : w426023 a b ∈ (w184345 D D).v460018 (w779923 D U) (w426023 y y) ↔ D.w496948 U a ∧ b ∈ D.v460018 U a := by
  have m := w154952.2 h.2.2
  have e : (w426023 a b - w426023 y y ∈ w398963 (w779923 D U)) ↔ a ∈ w398963 (nz D U) ∧ b - a ∈ w398963 U := by
    rw [w155990, w953947, sub_sub_sub_cancel_right, Submodule.sub_mem_iff_left _ m]
  exact ⟨fun k => ⟨⟨((w719340 a b).1 k.1).1, h.2.1, w154952.1 (e.1 k.2).1⟩, ((w719340 a b).1 k.1).2, (e.1 k.2).2⟩,
    fun k => ⟨(w719340 a b).2 ⟨k.1.1, k.2.1⟩, e.2 ⟨w154952.2 k.1.2.2, k.2.2⟩⟩⟩
theorem w823540 (lv : F.w249175) {M : ℕ} (h3 : 3 ∣ M) {y p q : w295602 D.n ℝ} (h : D.w496948 U y) :
    w426023 p q ∈ w059429 ((w184345 D D).w499190 M) ((w184345 D D).v460018 (w779923 D U) (w426023 y y)) ↔
      ∃ a, D.w496948 U a ∧ p ∈ w059429 (D.w499190 M) {a} ∧ q ∈ w059429 (D.w499190 M) (D.v460018 U a) := by
  constructor
  · rintro ⟨γ, g, u, hu, e⟩
    obtain ⟨α, c, β, d, rfl⟩ := (w005403 lv h3 γ).1 g
    obtain ⟨a, b, rfl⟩ := w133794 (n := D.n) (n' := D.n) u
    obtain ⟨e1, e2⟩ := (w584070 _ _ _ _).1 (e.trans (w055416 α β a b))
    exact ⟨a, ((w868563 h).1 hu).1, ⟨α, c, a, rfl, e1⟩, β, d, b, ((w868563 h).1 hu).2, e2⟩
  · rintro ⟨a, k, ⟨α, c, _, rfl, rfl⟩, β, d, b, hb, rfl⟩
    exact ⟨v908891 α β, (w005403 lv h3 _).2 ⟨α, c, β, d, rfl⟩, w426023 _ b, (w868563 h).2 ⟨k, hb⟩, (w055416 α β _ b).symm⟩

theorem rel (ch : N.w722121) (cn : w964983.w731612) (lv : F.w249175) (base : w006228) (alg : w655437) : w243048 := by
  intro D M κ _ θ 𝒯 m0 w894543 B U
  by_cases ex : ∃ y, D.w496948 U y
  swap
  · exact ⟨{1}, 0, fun y h => (ex ⟨y, h⟩).elim, fun p _ q _ a b _ _ =>
      ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim, fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨y, h⟩ := ex
  obtain ⟨r, Θ, 𝒮, E⟩ := base (w184345 D D) M m0 w894543
  have w962180 : (w184345 D D).w496948 (w779923 D U) (w426023 y y) := L.w115923 ⟨(w719340 y y).2 ⟨h.1, h.1⟩, w448492 h.2.1,
    w953947.2 ⟨w154952.2 h.2.2, by rw [sub_self]; exact zero_mem _⟩⟩
  obtain ⟨T, hT, eT⟩ := (alg _ M _ Θ 𝒮 m0 w894543 E _ _ w962180).1.1
  obtain ⟨k, w450000, w338389⟩ := B.full
  obtain ⟨l, -, w864189⟩ := E.full
  have key : ∀ F ∈ T, ∃ f : MvPolynomial (κ ⊕ κ) ℂ, ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (eval (Sum.elim (a • θ p) (b • θ q)) f = 0 ↔ F (w426023 p q) = 0) := fun F hF => by
    obtain ⟨j, P, hP, -, rfl⟩ := hT hF
    have w357546 : (w184345 D D).w387038 M (k * (l * j)) fun u => eval (Θ u) (P ^ k) := by
      rw [show k * (l * j) = l * (j * k) by ring]
      exact (w864189 _ _).2 ⟨_, hP.pow k, fun _ _ => rfl⟩
    obtain ⟨N, Q, R, ho, e⟩ := w597172 D.X D.X θ θ (fun p q => eval (Θ (w426023 p q)) (P ^ k)) (l * j) (l * j)
      (fun q hq => (w338389 _ _).1 (w720207 ch cn lv w894543 w357546 hq)) fun p hp => (w338389 _ _).1 (w008843 ch cn lv w894543 w357546 hp)
    refine ⟨∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i), fun p hp q hq a b a0 w277002 => ?_⟩
    have : eval (Sum.elim (a • θ p) (b • θ q)) (∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i)) =
        (a * b) ^ (l * j) * eval (Θ (w426023 p q)) P ^ k := by
      rw [← map_pow, show eval (Θ (w426023 p q)) (P ^ k) = _ from e p hp q hq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, eval_rename, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, w145791 (ho i).1, w145791 (ho i).2, mul_pow]
      ring
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ (mul_ne_zero a0 w277002)), pow_eq_zero_iff w450000.ne']
  choose! f hf using key
  obtain ⟨𝓡, e⟩ := IsNoetherian.noetherian (Ideal.span (f '' T))
  refine ⟨𝓡, D.w457948 U y, fun x k => (w098722 h k.1).antisymm (w098722 k h.1), fun p hp q hq a b a0 w277002 => ?_⟩
  have s : ∀ S : Set (MvPolynomial (κ ⊕ κ) ℂ), (∀ g ∈ S, eval (Sum.elim (a • θ p) (b • θ q)) g = 0) ↔
      Ideal.span S ≤ RingHom.ker (eval (Sum.elim (a • θ p) (b • θ q))) := fun S =>
    ⟨fun h => Ideal.span_le.2 fun g m => RingHom.mem_ker.2 (h g m), fun h g m => RingHom.mem_ker.1 (h (Ideal.subset_span m))⟩
  refine ((s 𝓡).trans ?_).trans (w823540 lv w894543 h)
  rw [show Ideal.span (𝓡 : Set _) = Ideal.span (f '' T) from e, ← s, eT, Set.forall_mem_image]
  exact ⟨fun k => ⟨(w719340 p q).2 ⟨hp, hq⟩, fun F hF => (hf F hF p hp q hq a b a0 w277002).1 (k hF)⟩,
    fun k F hF => (hf F hF p hp q hq a b a0 w277002).2 (k.2 F hF)⟩

end w581521.G.w438850

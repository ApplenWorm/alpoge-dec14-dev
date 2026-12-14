import P.M65852

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.Ab
open Matrix w581521.L w581521.w063846 w581521.H
open w581521.v286093 (w680328 w963817 v834731 w627527)
open w581521.w234091 (w568142)
open w581521.w234091.w475849 (w215466 w773200)
open w810138.w527224 (w488775 v968609)
open w810138.w527224.G (w006661 w136660)
variable {D : w063846} {G : Type} [Group G] {ρ : Bool → G →* D.w499190 3} {𝒯 : Set (Bool → w295602 D.n ℝ)} {A : Set G}

def w353116 (R : Type) [CommRing R] : D.w499190 3 →* w427199 D.n R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (D.w499190 3).subtype)
def w244176 {R : Type} [CommRing R] (v : w427199 D.n R) : Subgroup (D.w499190 3) where
  carrier := {δ | Commute (w353116 R δ) v}
  one_mem' := by change Commute _ _; rw [map_one]; exact Commute.one_left v
  mul_mem' a b := by change Commute _ _; rw [map_mul]; exact Commute.mul_left a b
  inv_mem' {a} h := Commute.units_inv_left (u := (w353116 R).toHomUnits a) h
theorem v825352 (γ : D.w499190 3) : w678029 γ⁻¹.1.1 * w678029 γ.1.1 = 1 := (w619373 γ.1).2
theorem m768693 (γ : D.w499190 3) : w678029 γ.1.1 * w678029 γ⁻¹.1.1 = 1 := (w619373 γ.1).1
theorem w226997 (γ : D.w499190 3) (x : w295602 D.n ℝ) : v089970 γ.1 (v089970 γ⁻¹.1 x) = x :=
  (w963817 _ _ _).symm.trans ((congrArg (v089970 · x) (mul_inv_cancel γ.1)).trans (v834731 x))
theorem w965085 (a : w295602 D.n ℤ) : w678029 (ad D.L ℤ a) = ad D.L ℝ (w729349 (w684624 a)) := by
  rw [w691207, w773200]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem w962675 {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)
section
variable (lv : F.w249175)
include lv
theorem v905798 (γ : D.w499190 3) : w323984 D.L D.y₀ γ.1 := (((lv D 3).1 _).1 γ.2).1
theorem w104569 (γ : D.w499190 3) (x : w295602 D.n ℝ) : ad D.L ℝ (v089970 γ.1 x) = w678029 γ.1.1 * ad D.L ℝ x * w678029 γ⁻¹.1.1 := w490301 (v905798 lv γ) x
theorem w177758 (γ δ : D.w499190 3) (a b : w295602 D.n ℝ) (y : w427199 D.n ℤ) :
    w678029 γ.1.1 * w387423 (v089970 γ⁻¹.1 a) (v089970 δ⁻¹.1 b) (w678029 y) * w678029 δ⁻¹.1.1 = w387423 a b (w678029 (γ.1.1 * y * δ⁻¹.1.1)) := by
  rw [w775884, w775884, w104569 lv, w104569 lv, inv_inv, inv_inv, w064635, w064635]
  linear_combination (norm := noncomm_ring) m768693 γ * ad D.L ℝ a * w678029 γ.1.1 * w678029 y * w678029 δ⁻¹.1.1 -
    w678029 γ.1.1 * w678029 y * w678029 δ⁻¹.1.1 * ad D.L ℝ b * m768693 δ
theorem w658843 (F : w889322 ρ 𝒯) {i j Λ} (h : v601406 (ρ j) (ρ i) Λ) {τ} (m : τ ∈ 𝒯) {y} (hy : y ∈ Λ) (e : w387423 (τ j) (τ i) (w678029 y) ∈ w869456 Λ)
    (γ : G) : w387423 (τ j) (τ i) (w678029 ((ρ j γ).1.1 * y * (ρ i γ)⁻¹.1.1)) ∈ w869456 Λ := by
  have k := add_mem (F.key i j Λ h _ ((F.mem τ m).2 γ⁻¹) τ m _ (w696644 hy)) e
  rw [w769228, map_inv, map_inv] at k
  exact w177758 lv (ρ j γ) (ρ i γ) _ _ y ▸ w869499 (h γ) _ k
theorem w938308 (F : w889322 ρ 𝒯) {W : w508236 D.n} (h : ∀ γ, ∀ a ∈ W, w430843 (ρ false γ).1 *ᵥ a ∈ W) {t t'} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯)
    {x} (m : x ∈ w398963 W) : ad D.L ℝ (t false - t' false) *ᵥ x ∈ w398963 W := by
  obtain ⟨k, z, w622489, sp⟩ := v286093.w053906 W
  have i : v601406 (ρ false) (ρ false) (ad D.L ℤ '' {a | w684624 a ∈ W}) := by
    rintro γ _ ⟨a, q, rfl⟩
    exact ⟨(ρ false γ).1.1 *ᵥ a, show w684624 _ ∈ W by rw [w680328]; exact h γ _ q, w490301 (R := ℤ) (v905798 lv _) a⟩
  obtain ⟨u, hu, e⟩ := w237358 LinearMap.id ((w398963 W).map (w447472 D.L ℝ))
    (by rintro _ ⟨a, q, rfl⟩; exact ⟨_, w663332 q, (w965085 a).symm⟩) _ (F.key false false _ i t ht t' ht' (w447472 D.L ℝ x)
      (Submodule.mem_comap.1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨z i, w622489 i, rfl⟩, w965085 _⟩) (sp m))))
  exact w304938 D.mem (e.trans (w343292 _ x).symm) ▸ hu
end

def w328107 (σ σ' : G →* D.w499190 3) (A : Set G) (y : w427199 D.n ℤ) : Set (w427199 D.n ℤ) :=
  (fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) '' (Submonoid.closure A : Set G)
theorem w469956 {σ σ' : G →* D.w499190 3} {y : w427199 D.n ℤ} {γ : G} (h : γ ∈ Submonoid.closure A) :
    ∀ z ∈ w328107 σ σ' A y, (σ γ).1.1 * z * (σ' γ)⁻¹.1.1 ∈ w328107 σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, mul_assoc]
theorem w585817 {σ σ' : G →* D.w499190 3} {y : w427199 D.n ℤ} : y ∈ w328107 σ σ' A y := ⟨1, one_mem _, by simp⟩
theorem v072991 {n c : ℕ} {w : Fin n → G} {o : G → w427199 D.n ℤ} (hw : ∀ i, v968609 A c (w i))
    (sp : ∀ γ ∈ Submonoid.closure A, w678029 (o γ) ∈ w869456 (Set.range (o ∘ w))) :
    Set.range (o ∘ w) ⊆ o '' Submonoid.closure A ∧ w869456 (Set.range (o ∘ w)) = w869456 (o '' Submonoid.closure A) :=
  have sub : Set.range (o ∘ w) ⊆ o '' Submonoid.closure A := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  ⟨sub, le_antisymm (Submodule.span_mono (Set.image_mono sub))
    (w237358 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))⟩
theorem w659718 (w395834 : w864606) (cg : w335065) (D : w063846) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.w499190 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → w488775 B y → w681938 σ A B → w681938 σ' A B → D.w496948 U τ → D.v547096 U N v → (N : ℝ) ≤ B → Stab (w387423 τ τ) (w328107 σ σ' A y) →
      (∀ z ∈ w869456 (w328107 σ σ' A y), Commute z (w678029 v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ w328107 σ σ' A y, Commute (w293067 l z) (w293067 l v)) → l ∣ m := by
  obtain ⟨c₁, w395834⟩ := w395834 D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := w395834 G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := v072991 hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (w962675 hB _))
    (hN.trans (w962675 hB _)) (fun i => w006661 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

variable (ρ A) in
def w917188 : Set (D.w499190 3 × D.w499190 3) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
variable (ρ A) in
def w860844 : Set (w427199 D.n ℤ) := w328107 (MonoidHom.fst _ _) (MonoidHom.snd _ _) (w917188 ρ A) 1
theorem w772630 (gen : Submonoid.closure A = ⊤) (j : Bool) : v601406 (ρ j) (ρ false) (w860844 ρ A) := fun γ =>
  have : Submonoid.closure A ≤ (Submonoid.closure (w917188 ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  w469956 (σ := MonoidHom.fst _ _) (σ' := MonoidHom.snd _ _) (γ := (ρ j γ, ρ false γ)) (this (gen ▸ Submonoid.mem_top γ))
theorem w190999 {P : w427199 D.n ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ w860844 ρ A, P y → P ((ρ j a).1.1 * y * (ρ false a)⁻¹.1.1)) : ∀ y ∈ w860844 ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Subgroup.coe_mul,
      Units.val_mul, mul_assoc] at this ⊢
    exact this
theorem w681738 {l : ℕ} {v v' : w427199 D.n (ZMod l)} (hl : ∀ γ, w353116 _ (ρ true γ * (ρ false γ)⁻¹) * v = v' * w353116 _ (ρ true γ * (ρ false γ)⁻¹)) :
    ∀ y ∈ w860844 ρ A, Commute (w293067 l y) v := by
  obtain rfl : v = v' := by simpa only [map_one, inv_one, mul_one, one_mul] using hl 1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ w244176 v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · exact hl γ
  have k := w190999 (ρ := ρ) (A := A) (P := fun y => ∃ δ : D.w499190 3, y = δ.1.1 ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ w244176 v)
    ⟨1, rfl, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, rfl, fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rwa [map_one, inv_one, mul_one, one_mul] at this

theorem w968166 : w302907 := fun lv eq un w395834 cg D => by
  obtain ⟨c, rr⟩ := w659718 w395834 cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun w029510 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := w772630 (ρ := ρ) gen
    have w582664 : Stab (w387423 b b) (w860844 ρ A) := w237358 _ _ (w190999
      (by rw [w957317, w775884, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => w658843 lv F (st j) hb hy ih a)
    refine (rr _ _ _ (w917188 ρ A) 1 B U _ N v hB (w006661 w136660 (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, w029510 a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => w769228 _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (w582664 y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, w567354, sub_zero] at k)).symm⟩) fun ⟨m, m1, w066881, w894543⟩ => ⟨m, m1, w066881, fun l v' hl => w894543 l (w681738 hl)⟩
    rw [w104569 lv]
    refine w869499 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (w696644 w585817)
    rwa [w957317, w775884, mul_one, one_mul, ← w550753, sub_sub_sub_cancel_right] at this
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : v601406 (ρ false) (ρ false) (w328107 (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => w469956 (top γ)
    have w391106 : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have w833695 : Stab (w387423 (s false) (s false)) (w328107 (ρ false) (ρ false) A (ρ false T).1.1) := w237358 _ _ fun z hz => by
      obtain ⟨Z, w617143, w020316⟩ := F.split
      rw [← w769228 _ _ Z Z]
      refine add_mem (w020316 _ st s hs _ (w696644 hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := w104569 lv (ρ false (γ * T * γ⁻¹)) Z
      rw [w617143] at this
      simp only [w391106]
      rw [w775884, congrArg (· * w678029 _) this, mul_assoc, v825352, mul_one, sub_self]
      exact zero_mem _
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN w833695).imp (fun h => ⟨s false - v089970 (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, w066881, w894543⟩ => ⟨m, m1, w066881, fun l hl => w894543 l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ w244176 (w678029 v) := h _ (w696644 ⟨γ, top γ, rfl⟩)
      have m' : Commute (w678029 ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (w678029 v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (w869499 (st γ) _ (w833695 _ (w696644 w585817)))).mul_left m'
      rw [w064635, w064635, w775884, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (w678029 (ρ false γ).1.1), v825352, mul_one,
        mul_assoc (w678029 (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), m768693, mul_one, ← w104569 lv, ← w550753, ← w104569 lv] at this
      exact this
    · rw [mulVec_sub, w567354, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (v286093.w688049 (v905798 lv _) hn.1)).1 k
      have w857491 : ∀ k : ℕ, s false = v089970 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (v834731 _).symm
        | succ k ih => rw [pow_succ, w963817, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (w857491 k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [w391106] using hl γ

variable {U V W : w508236 D.n} {x y : w295602 D.n ℝ}
theorem w883247 : x ∈ w398963 (w568142 D U U) ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ w729349 a ∈ w398963 U :=
  ⟨fun h a m => w990276.2 fun φ => by rw [w194913, w605519]; exact neg_mem (w215466.1 (w990276.1 h φ) a m),
    fun h => w990276.2 fun φ => w215466.2 fun a m => by rw [w605519, ← w194913]; exact neg_mem (w990276.1 (h a m) φ)⟩
theorem w062943 : D.Sub (w568142 D U U) := fun u p u' p' => w215466.2 fun c k => by
  rw [v511422, w605519 u]
  exact add_mem (w215466.1 p' _ (w215466.1 p c k)) (neg_mem (w215466.1 p _ (w215466.1 p' c k)))
theorem w601793 (pf : D.w107538 V = V) (le : V ≤ W) {z} (h : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ w568142 D W W) : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ W :=
  fun _ m => (Submodule.span_le (p := W.comap (ad D.L ℚ z).mulVecLin)).2 (by
    rintro _ ⟨b, p, c, q, rfl⟩
    change ad D.L ℚ z *ᵥ ad D.L ℚ b *ᵥ c ∈ W
    rw [v511422, w605519 (ad D.L ℚ z *ᵥ b)]
    exact add_mem (neg_mem (w215466.1 (h b p) c (le q))) (w215466.1 (h c q) b (le p))) (pf.ge m)
theorem v668078 (a : D.w668408 U y) (b : ∀ u ∈ U, ∀ u' ∈ U, ad D.L ℚ u *ᵥ u' ∈ W) : w398963 (w568142 D U U) ⊓ D.pp y ≤ w398963 W := fun x m => by
  rw [← neg_mem_iff, ← w769347 a.1 m.2, w605519 y x]
  exact w359305 (fun u p u' q => w663332 (b u p u' q)) y a.2.2 _ (neg_mem (w922871 (w883247.1 m.1) y a.2.2))
theorem w854581 (t : D.v970510 V y) (o : D.w496948 W y) (le : V ≤ W) (h : w398963 W ⊓ D.pp y ≤ w398963 V) : W ≤ w568142 D V V :=
  fun a m => w215466.2 fun b q => by
  have s := t.1.2.1
  rw [w605519]
  refine neg_mem (t.2 (V ⊓ V.comap (ad D.L ℚ a).mulVecLin) (fun u p u' p' => ⟨s u p.1 u' p'.1, ?_⟩) ?_ q).2
  · change ad D.L ℚ a *ᵥ ad D.L ℚ u *ᵥ u' ∈ V
    rw [v511422]
    exact add_mem (s _ p.2 _ p'.1) (s _ p.1 _ p'.2)
  · rintro _ ⟨x1, z, rfl⟩
    have c := v286093.w807714 o (o.2.2 a m)
    refine w442435.ge ⟨x1, w034229.2 ?_⟩
    rw [← w691207, ← add_sub_cancel_right (ad D.L ℝ (w729349 a)) (ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w729349 a)), ← w512220, sub_mulVec]
    refine sub_mem (h ⟨w383338 o.2.1 _ (add_mem (w663332 m) c) _ (w627527 le x1), ?_⟩) (w383338 s _ (h ⟨c, _, rfl⟩) _ x1)
    rw [mulVecLin_apply, v511422, w605519 _ y, mulVec_add, w769347 (x := ad D.L ℝ y *ᵥ w729349 a) o.1 ⟨_, rfl⟩, add_neg_cancel, neg_zero, w611040,
      zero_mulVec, zero_add]
    exact ⟨_, rfl⟩
theorem v537254 (lv : F.w249175) (F : w889322 ρ 𝒯) {s} (hs : s ∈ 𝒯) (a : D.w668408 U (s false)) : ∃ W ≤ U,
    (∀ x, (∀ γ, v089970 (ρ false γ).1 x ∈ w398963 U) → x ∈ w398963 W) ∧ ∀ t ∈ 𝒯, D.w496948 W (t false) := by
  obtain ⟨W, mem⟩ : ∃ W, ∀ x, x ∈ w398963 W ↔ ∀ γ, v089970 (ρ false γ).1 x ∈ w398963 U := ⟨⨅ γ, U.comap (w430843 (ρ false γ).1).mulVecLin, fun x => by
    rw [iInf, w791294, Set.forall_mem_range]
    exact forall_congr' fun γ => by rw [w034229, v286093.w555126]⟩
  have st : ∀ γ, ∀ x ∈ w398963 W, v089970 (ρ false γ).1 x ∈ w398963 W := fun γ x m => (mem _).2 fun δ => by
    have := (mem x).1 m (δ * γ)
    rwa [map_mul, Subgroup.coe_mul, w963817] at this
  have k := @w938308 _ _ _ _ _ lv F W fun γ b m => w619814.1 (by rw [v286093.w149188, v286093.w555126]; exact st γ _ (w663332 m))
  have w059037 : ∀ (γ : D.w499190 3) b c, v089970 γ.1 (ad D.L ℝ b *ᵥ c) = ad D.L ℝ (v089970 γ.1 b) *ᵥ v089970 γ.1 c := fun γ => w954675.w059037 (w787498 (v905798 lv γ))
  have le : w398963 W ≤ w398963 U := fun x m => by
    have := (mem x).1 m 1
    rwa [map_one, Subgroup.coe_one, v834731] at this
  refine ⟨W, w156905.1 le, fun x => (mem x).2, fun t ht => ⟨(F.mem t ht).1 _, fun b p c q => w619814.1 ((mem _).2 fun γ => ?_),
    fun b p => ?_⟩⟩
  · rw [← w412362, w059037]
    exact w383338 a.2.1 _ ((mem _).1 (w663332 p) γ) _ ((mem _).1 (w663332 q) γ)
  · rw [← sub_add_cancel (t false) (s false), w512220, add_mulVec]
    refine add_mem (k ht hs (w663332 p)) ((mem _).2 fun γ => ?_)
    rw [w059037, ← sub_add_cancel (v089970 (ρ false γ).1 (s false)) (s false), w512220, add_mulVec]
    exact add_mem (le (k ((F.mem s hs).2 γ) hs (st γ _ (w663332 p)))) (w383338 a.2.1 _ a.2.2 _ ((mem _).1 (w663332 p) γ))

theorem w138714 : w064036 := fun lv _ w497427 w485162 _ _ w001567 D => by
  obtain ⟨c, w001567⟩ := w001567 D
  refine ⟨2 * c, fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, w838305, w862646⟩ ha' hd hN hn => ?_⟩
  have w464246 : ∀ {U y}, D.w496948 U y → D.w668408 (w568142 D U U) y := fun o => ⟨o.1, w062943, w883247.2 o.2.2⟩
  obtain ⟨W, le, mem, w831843⟩ := v537254 lv F hs (w464246 (w115923 ha.1))
  obtain ⟨V, w456038, w475049, w303567⟩ := (w485162 D W _).1 (w831843 s hs)
  have pf := ((w485162 D V _).2 w475049).2.1
  have w824431 : w398963 W ⊓ D.pp (s false) ≤ w398963 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w627527 w456038)) (by
    rw [w396689 (w831843 s hs), w396689 w475049.1]
    exact Nat.mul_le_mul_left 2 ((w497427 D W _ (w831843 s hs)).2.1 V w475049.1 w303567.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.v804134 (s false) := w475049.2 _ (w958473 hn.1).2.1 ((inf_le_inf_right _ (w627527 (w456038.trans le))).trans (v668078 ha.1 ha.2))
  have o' := w115923 ha'.1
  have m0 := (((w497427 D U' _ o').2.1 _ (w115923 (w464246 o')) fun _ m => ⟨m.1, w627527 (fun a q => w215466.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (v668078 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (w464246 hn).2.2 (w464246 o').2.2⟩
  have w066881 : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have w894543 : D.v804134 (τ false) ≤ w568142 D W W := sInf_le (w464246 (w831843 τ hτ)).2
  obtain ⟨M, n1, w570428⟩ := w001567 U' V _ N' hn w475049.1 w066881 (fun z q => w601793 pf le_rfl fun a h => w854581 w475049 (w831843 s hs) w456038 w824431
    (w601793 pf w456038 (fun a h => w894543 (ha'.2 z q a (w066881 h))) a h)) pf hd
  refine ⟨V, M, fun h0 => w862646 ?_, w475049, m1, w570428, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (w934931 (U := V) (W := ⊥)).2 (fun w k => ?_) (w824431 ⟨v286093.w807714 (w831843 s hs) (mem x fun γ =>
      w883247.2 ((w136136 p (w115923 ha.1) _).1 (w838305 γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end w581521.w399875.Ab

import P.M89282
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w328107 {G : Type} [Group G] (σ σ' : G →* w467740 g) (A : Set G) (y : w662671 g ℤ) : Set (w662671 g ℤ) :=
  (fun γ => w416691 (σ γ) * y * w416691 (σ' γ)⁻¹) '' (Submonoid.closure A : Set G)
theorem w469956 {G : Type} [Group G] {σ σ' : G →* w467740 g} {A : Set G} {y : w662671 g ℤ} {γ : G}
    (h : γ ∈ Submonoid.closure A) : ∀ z ∈ w328107 σ σ' A y, w416691 (σ γ) * z * w416691 (σ' γ)⁻¹ ∈ w328107 σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, w027128, mul_assoc]
theorem w585817 {G : Type} [Group G] {σ σ' : G →* w467740 g} {A : Set G} {y : w662671 g ℤ} : y ∈ w328107 σ σ' A y :=
  ⟨1, one_mem _, by simp [w513907]⟩
theorem w962675 {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)

theorem v153280 (w395834 : w864606) (cg : w335065) (g : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* w467740 g) (A : Set G)
    (y : w662671 g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → w488775 B y → w681938 σ A B → w681938 σ' A B → w496948 𝔥 τ → v547096 𝔥 N v →
    (N : ℝ) ≤ B → Stab (w387423 (w040329 τ) (w040329 τ)) (w328107 σ σ' A y) → (∀ z ∈ w869456 (w328107 σ σ' A y), z * w678029 v = w678029 v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ w328107 σ σ' A y, w385141 l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, w395834⟩ := w395834 g
  obtain ⟨c₂, cg⟩ := cg g
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := w395834 G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => w416691 (σ (w i)) * y * w416691 (σ' (w i))⁻¹) ⊆ w328107 σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : w869456 (Set.range fun i => w416691 (σ (w i)) * y * w416691 (σ' (w i))⁻¹) = w869456 (w328107 σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (w237358 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (w962675 hB _)) (hN.trans (w962675 hB _))
    (fun i => w006661 (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

theorem w708840 (γ : w467740 g) (x : v460876 g ℝ) : w411305 (w919917 ℝ γ x) = w678029 (w416691 γ) * w411305 x * w678029 (w416691 γ⁻¹) := by
  rw [w649775, mul_assoc, w616202, mul_one]
theorem w196299 {x : v460876 g ℤ} (h : w238469 x) : w238469 (x.map (Int.cast : ℤ → ℝ)) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h
  have w513829 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [map_add, map_mul, map_mul, w513829, map_zero] at h
  exact h
theorem w696869 {G : Type} [Group G] (σ : G →* w467740 g) (γ T : G) :
    w416691 (σ γ) * w411305 ((σ T).1 - 1) * w416691 (σ γ)⁻¹ = w411305 ((σ (γ * T * γ⁻¹)).1 - 1) := by
  rw [w272353, mul_sub, sub_mul, mul_one, w729119, map_mul, map_mul, map_inv]; rfl
theorem v367423 (γ : w467740 g) : (γ.1 - 1).map (Int.cast : ℤ → ℝ) = w154094 ℝ γ - 1 := by
  have := map_sub (Int.castRingHom ℝ).mapMatrix γ.1 1
  rw [map_one] at this; exact this

theorem v073874 : w831676 := fun l1 _ w395834 w823203 cg g => by
  obtain ⟨c, rr⟩ := v153280 w395834 cg g
  obtain ⟨_, -, w823203⟩ := w823203 g
  refine ⟨c, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := w328107 (ρ false) (ρ false) A (w411305 ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (w869456 Λ).comap (w447472 ℝ), w919917 ℝ (ρ false γ) x ∈ (w869456 Λ).comap (w447472 ℝ) := fun γ x hx => by
    change w411305 (_ : v460876 g ℝ) ∈ w869456 Λ
    rw [w708840]; exact w869499 (w469956 (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (w237358 _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, w196299 h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, w066881, w894543⟩ => ⟨m, m1, w066881, fun l hl => w894543 l ?_⟩
  · obtain ⟨Z, w617143, w020316⟩ := F.split false
    have m := w696644 hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [w696869, w940235, v367423] at m ⊢
    have := w020316 _ hU s hs _ m
    have e := w617143 (γ * T * γ⁻¹)
    have e' := w428556 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [w775884, ← w184190]
    change w411305 (_ : v460876 g ℝ) ∈ w869456 Λ at this
    convert this using 2
    unfold w919917 at e
    generalize w154094 ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize w154094 ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (w823203 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change w411305 (_ : v460876 g ℝ) ∈ w869456 Λ
    rw [← w940235]; exact w696644 w585817
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := w196299 h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := w379283 a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * w814766 (s false) * xᵀᵀ * 1 = 0 := by
        unfold w238469 at k
        rw [transpose_transpose, w814766]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * w040329 (s false) * h2'
          - k * w040329 (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [w696869] using hl γ

def w244176 (l : ℕ) (v : w662671 g ℤ) : Subgroup (w467740 g) where
  carrier := {δ | w385141 l (w416691 δ * v - v * w416691 δ)}
  one_mem' := fun a b => by simp [w513907]
  mul_mem' {a b} ha hb := by
    change w385141 l _
    convert w493598 (w899084 (w416691 a) hb) (w307545 ha (w416691 b)) using 1
    rw [w027128]; noncomm_ring
  inv_mem' {a} ha := by
    change w385141 l _
    convert w923038 (w307545 (w899084 (w416691 a⁻¹) ha) (w416691 a⁻¹)) using 1
    linear_combination (norm := noncomm_ring) w107333 a * v * w416691 a⁻¹ - w416691 a⁻¹ * v * w787193 a

section
variable {G : Type} [Group G] (ρ : Bool → G →* w467740 g) (A : Set G)
def w917188 : Set (w467740 g × w467740 g) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
def w860844 : Set (w662671 g ℤ) := w328107 (MonoidHom.fst (w467740 g) (w467740 g)) (MonoidHom.snd _ _) (w917188 ρ A) 1
variable {ρ A}
theorem w772630 (gen : Submonoid.closure A = ⊤) (j : Bool) (γ : G) :
    ∀ y ∈ w860844 ρ A, w416691 (ρ j γ) * y * w416691 (ρ false γ)⁻¹ ∈ w860844 ρ A := by
  have : Submonoid.closure A ≤ (Submonoid.closure (w917188 ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  have h : (ρ j γ, ρ false γ) ∈ Submonoid.closure (w917188 ρ A) := this (gen ▸ Submonoid.mem_top γ)
  have := w469956 (σ := MonoidHom.fst (w467740 g) (w467740 g)) (σ' := MonoidHom.snd _ _) (y := 1) h
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at this
  exact this
theorem w190999 {P : w662671 g ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ w860844 ρ A, P y → P (w416691 (ρ j a) * y * w416691 (ρ false a)⁻¹)) : ∀ y ∈ w860844 ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa only [map_one, inv_one, w513907, mul_one] using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, w027128,
      mul_assoc] at this ⊢
    exact this
theorem w681738 {l : ℕ} {v v' : w662671 g ℤ}
    (hl : ∀ γ, w385141 l (w416691 (ρ true γ * (ρ false γ)⁻¹) * v - v' * w416691 (ρ true γ * (ρ false γ)⁻¹))) :
    ∀ y ∈ w860844 ρ A, w385141 l (y * v - v * y) := by
  have h1 := hl 1
  simp only [map_one, inv_one, mul_one, w513907, one_mul] at h1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ w244176 l v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · have := w434880 (hl γ) (w307545 h1 (w416691 (ρ true γ * (ρ false γ)⁻¹)))
      rw [sub_mul, sub_sub, add_sub_cancel] at this
      exact this
  have k := w190999 (ρ := ρ) (A := A) (P := fun y => ∃ δ, y = w416691 δ ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ w244176 l v)
    ⟨1, w513907.symm, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, by rw [w027128, w027128], fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rw [map_one, inv_one, mul_one, one_mul] at this
  exact this
end

theorem v385814 : w350914 := fun l1 _ w395834 w823203 cg w249014 g => by
  obtain ⟨c, rr⟩ := v153280 w395834 cg g
  obtain ⟨_, -, w823203⟩ := w823203 g
  refine ⟨c, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := w772630 (ρ := ρ) gen
  have w582664 : Stab (w387423 (w040329 b) (w040329 b)) (w860844 ρ A) := w237358 _ _ (w190999
    (by rw [w957317, w775884, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((w249014 g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have w833695 : Stab (w387423 (w040329 (s false)) (w040329 (s false))) (w860844 ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (w582664 y hy)
    rwa [w769228, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : w681938 (MonoidHom.fst (w467740 g) (w467740 g)) (w917188 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : w681938 (MonoidHom.snd (w467740 g) (w467740 g)) (w917188 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (w006661 w136660 (by linarith)) s1 s2 hn hp hN w833695).imp
    (fun h => ⟨w040329 (s true) - w040329 (s false), w253527 ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (w318737 l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, w066881, w894543⟩ => ⟨m, m1, w066881, fun l v' hl => w894543 l (w681738 hl)⟩
  · refine (w823203 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [w708840]
    refine w869499 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (w696644 w585817)
    rwa [w957317, w775884, mul_one, one_mul, ← w670152, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e

end w810138.w527224.G

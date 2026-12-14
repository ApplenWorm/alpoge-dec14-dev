import P.M40020

namespace w439130.w705092.Order

open Equiv Filter

private def w903990 (d : ℕ) : Subgroup (MulAut (v895175 d)) where
  carrier := {φ | φ (v394181 Finset.univ) = v394181 Finset.univ ∧ ∀ g, w077945 (φ g) = w077945 g}
  mul_mem' := by
    rintro φ ψ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨by simp [MulAut.mul_apply, h₁, h₃], fun g => by simp [MulAut.mul_apply, h₂, h₄]⟩
  one_mem' := ⟨rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro φ ⟨h₁, h₂⟩
    refine ⟨?_, fun g => ?_⟩
    · conv_lhs => rw [← h₁]
      exact MulAut.inv_apply_self _ φ _
    · rw [← h₂ (φ⁻¹ g), MulAut.apply_inv_self]

private def w058221 (d : ℕ) : Type :=
  {g : v895175 d // g ∉ Subgroup.zpowers (v394181 (d := d) Finset.univ)}

private lemma w143996 {d : ℕ} {φ : MulAut (v895175 d)} (hφ : φ ∈ w903990 d)
    {g : v895175 d} (hg : g ∉ Subgroup.zpowers (v394181 (d := d) Finset.univ)) :
    φ g ∉ Subgroup.zpowers (v394181 (d := d) Finset.univ) := by
  rintro ⟨k, hk⟩
  apply hg
  refine ⟨k, ?_⟩
  have h₁ : φ⁻¹ (v394181 Finset.univ) = v394181 Finset.univ :=
    ((w903990 d).inv_mem hφ).1
  simp only at hk ⊢
  rw [← MulAut.inv_apply_self _ φ g, ← hk, map_zpow, h₁]

@[instance_reducible] private def w221805 (d : ℕ) : MulAction (w903990 d) (w058221 d) where
  smul φ t := ⟨φ.1 t.1, w143996 φ.2 t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] w221805

private lemma w444404 {d : ℕ} (φ : w903990 d) (t : w058221 d) : (φ • t).1 = φ.1 t.1 :=
  rfl

private lemma w325213 {d : ℕ} {g : v895175 d} (k : ℤ)
    (hg : g ∉ Subgroup.zpowers (v394181 (d := d) Finset.univ)) :
    (v394181 Finset.univ) ^ k * g * (v394181 Finset.univ) ^ (-k) ∉
      Subgroup.zpowers (v394181 (d := d) Finset.univ) := by
  intro h
  apply hg
  have hδ : ∀ m : ℤ, (v394181 (d := d) Finset.univ) ^ m ∈ Subgroup.zpowers (v394181 Finset.univ) :=
    fun m => Subgroup.zpow_mem_zpowers _ m
  have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hδ (-k)) h) (hδ k)
  simpa [mul_assoc, ← zpow_add] using this

private def w467543 (d : ℕ) : Perm (w058221 d) where
  toFun t := ⟨(v394181 Finset.univ)⁻¹ * t.1 * v394181 Finset.univ, by
    simpa using w325213 (-1) t.2⟩
  invFun t := ⟨v394181 Finset.univ * t.1 * (v394181 Finset.univ)⁻¹, by
    simpa using w325213 1 t.2⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])

private def w163124 (d : ℕ) (w686387 : w550809) : w058221 (d + 2) :=
  ⟨v394181 {0}, (w686387 (d + 2) {0}).1 (Finset.singleton_nonempty 0) (by
    intro h
    have : (1 : Fin (d + 2)) ∈ ({0} : Finset (Fin (d + 2))) := h ▸ Finset.mem_univ _
    simp at this)⟩

private noncomputable def w411185 (d : ℕ) (w686387 : w550809) (g : v895175 (d + 2)) : w058221 (d + 2) :=
  if h : g ∈ Subgroup.zpowers (v394181 (d := d + 2) Finset.univ) then w163124 d w686387 else ⟨g, h⟩

private lemma w980154 {d : ℕ} {w686387 : w550809} {g : v895175 (d + 2)}
    (hg : g ∉ Subgroup.zpowers (v394181 (d := d + 2) Finset.univ)) : (w411185 d w686387 g).1 = g := by
  simp [w411185, hg]

private lemma w353989 {d : ℕ} {P : Finset (Fin d)} (hP : P ≠ Finset.univ) (π : Perm (Fin d)) :
    P.map π.toEmbedding ≠ Finset.univ := by
  intro h
  apply hP
  rw [← Finset.card_eq_iff_eq_univ] at h ⊢
  simpa using h

private lemma w601962 {d : ℕ} (P : Finset (Fin d)) (π : Perm (Fin d)) :
    (P.map π.toEmbedding)ᶜ = Pᶜ.map π.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

theorem w321834 : w274546 := by
  intro hW hC w686387 hL hR d
  obtain ⟨c, hc, hcz, w388551⟩ := hW (v895175 (d + 2)) w077945 (v394181 Finset.univ) (hC d)
  obtain ⟨lift, hmul, w214026, w090212⟩ := hL (d + 2)
  obtain ⟨N, hN, hsep⟩ := hR (d + 2)
  have hfix : ∀ π : Perm (Fin (d + 2)), lift π ∈ w903990 (d + 2) := fun π =>
    ⟨by simpa [Finset.map_univ_equiv] using w090212 π Finset.univ (by simp), w214026 π⟩
  have hnp : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      v394181 P ∉ Subgroup.zpowers (v394181 (d := d + 2) Finset.univ) := fun P h₁ h₂ =>
    (w686387 (d + 2) P).1 h₁ h₂
  have w848318 : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      (v394181 Pᶜ)⁻¹ * v394181 Finset.univ ∉ Subgroup.zpowers (v394181 (d := d + 2) Finset.univ) := by
    intro P h₁ h₂ h
    refine hnp Pᶜ ((Finset.compl_ne_univ_iff_nonempty Pᶜ).1 (by rwa [compl_compl])) (Finset.compl_ne_univ_iff_nonempty _ |>.2 h₁) ?_
    have := Subgroup.mul_mem _ (Subgroup.mem_zpowers (v394181 (d := d + 2) Finset.univ))
      (Subgroup.inv_mem _ h)
    simpa using this
  refine ⟨{
    G := w903990 (d + 2)
    N := fun j => (N j).comap (w903990 (d + 2)).subtype
    residual := ⟨fun j => ⟨(hN j).1.comap _, by have := (hN j).2; infer_instance⟩,
      fun g hg => (hsep g.1 fun h => hg (Subtype.ext h)).mono fun j hj h => hj h⟩
    T := w058221 (d + 2)
    c := c
    w292255 := hc
    w475532 := fun g s t => w388551 g.1 g.2.1 g.2.2 s t _ _ rfl rfl
    z := w467543 (d + 2)
    w165163 := fun g t => Subtype.ext (by
      change _ * _ * _ = g.1 (_ * _ * _)
      simp [map_mul, map_inv, g.2.1, w444404])
    w095699 := fun s t => hcz s t _ rfl
    lift := fun π => ⟨lift π, hfix π⟩
    lift_mul := fun π π' h => Subtype.ext (hmul π π' h)
    low := fun P => w411185 d w686387 (v394181 P)
    high := fun P => w411185 d w686387 ((v394181 Pᶜ)⁻¹ * v394181 Finset.univ)
    w948472 := fun P h₁ h₂ => ⟨fun π hπ => Subtype.ext ?_, fun π hπ => Subtype.ext ?_,
      fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩ }⟩
  · have hm := hnp _ (h₁.map) (w353989 h₂ π)
    change lift π (w411185 d w686387 (v394181 P)).1 = _
    rw [w980154 (hnp P h₁ h₂), w980154 hm, w090212 π P hπ]
  · have hm := w848318 _ (h₁.map) (w353989 h₂ π)
    change lift π (w411185 d w686387 _).1 = _
    rw [w980154 (w848318 P h₁ h₂), w980154 hm, map_mul, map_inv, (hfix π).1,
      w601962, w090212 π Pᶜ (fun p hp q hq hlt => by
        simp only [Finset.mem_compl, not_not] at hp hq
        exact hπ q hq p hp hlt)]
  · have hs := (w686387 (d + 2) Pᶜ).2 (fun p hp q hq => by
      simp only [Finset.mem_compl, not_not] at hp hq
      exact h q hq p hp)
    rw [w980154 (w848318 P h₁ h₂), w980154 (hnp P h₁ h₂), hs, compl_compl]
    group
  · have hs := (w686387 (d + 2) P).2 h
    change _ = (v394181 Finset.univ)⁻¹ * (w411185 d w686387 (v394181 P)).1 * v394181 Finset.univ
    rw [w980154 (w848318 P h₁ h₂), w980154 (hnp P h₁ h₂), hs]
    group

end w439130.w705092.Order

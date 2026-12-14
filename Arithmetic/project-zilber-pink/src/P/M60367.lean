module

public import P.M10802
public import P.M60476

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803
open w903466 w919496

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}
variable {w w' Θ : S.X}

theorem w193074.w972374 (h : S.w193074 T) (hz : S.v319415.Top (P₀ R) z) : S.w760293 z T ≤ 0 := by
  unfold w760293 w469344; linarith [hz (S.v510590 T), h.w316984]

theorem v970510.v346282 (hz : S.v319415.Top (P₀ R) z) (h : S.v970510 z T) (h' : S.v970510 z T') :
    S.v970510 z (T ⊔ T') ∧ S.v970510 z (T ⊓ T') ∧ S.v759745 T T' = 0 := by
  have hs := h.1.w758450 h'.1 z
  have h₁ := (h.1.v479243 h'.1).w972374 hz
  have h₂ := (h.1.v467638 h'.1).w972374 hz
  have h₃ := h.1.w377772 h'.1
  rw [h.2, h'.2] at hs
  exact ⟨⟨h.1.v479243 h'.1, by linarith⟩, ⟨h.1.v467638 h'.1, by linarith⟩, by linarith⟩

theorem w597430 (e : S.v319415.ν (P₀ R) w = S.v319415.ν (P₀ R) w') :
    S.v970510 w T ↔ S.v970510 w' T := by
  unfold v970510 w760293 w469344; rw [e]

theorem w656627 (hw : S.v319415.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ w593988.w530770 w Θ)
    (r : S.v319415.v977017 (P₀ R) w Θ) (r' : S.v319415.v977017 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.v970510 w' T) (h' : S.v970510 w T') {c₀ c₁ : ℝ} (lo : S.v500975 T ≤ (S.v602423 Θ).step c₀)
    (hi' : (S.v500975 T ⊔ S.v500975 T') ⊓ (S.v602423 Θ).step c₁ ≤ S.v500975 T') :
    S.v759745 T T' ≤ (c₁ - c₀) * rel (S.v500975 T) (S.v500975 T') := by
  obtain ⟨w112801, w578199⟩ := w641762 (R := R)
  have up : ∀ {V : S.w599178}, S.w193074 V → S.w760293 (w ⊞ Θ) V ≤ w593988.w530770 (S.v510590 V) Θ := fun {V} hV => by
    unfold w760293 w469344; linarith [w678855.Top.v645221 w112801 w578199 hw hD hi (S.v510590 V), hV.w316984]
  have w807418 : ∀ {z V}, S.v970510 z V → S.v319415.v977017 (P₀ R) z Θ →
      w593988.w530770 (S.v510590 V) Θ ≤ S.w760293 (z ⊞ Θ) V := fun {z V} hV w744206 => by
    have := hV.2; unfold w760293 w469344 at this ⊢; linarith [w744206 (S.v510590 V)]
  have w864910 := w807418 h r'
  rw [e, h.1.w792025] at w864910
  have w826075 := w807418 h' r
  rw [h'.1.w792025] at w826075
  have us := up (h.1.v479243 h'.1)
  rw [(h.1.v479243 h'.1).w792025, S.w620613] at us
  have w615437 := up (h.1.v467638 h'.1)
  rw [(h.1.v467638 h'.1).w792025, S.w341674] at w615437
  have a₁ := w560912.w493756 (le_sup_right : S.v500975 T' ≤ S.v500975 T ⊔ S.v500975 T') hi'
  have a₀ : c₀ * rel (S.v500975 T) (S.v500975 T') ≤ _ - _ := w560912.w780691 inf_le_left lo
  have := w919496.w391512 (S.v500975 T) (S.v500975 T')
  rw [show val (S.v500975 T ⊔ S.v500975 T') - val (S.v500975 T') = rel (S.v500975 T) (S.v500975 T') by
    unfold rel; linarith] at a₁
  linarith [h.1.w758450 h'.1 (w ⊞ Θ), sub_mul c₁ c₀ (rel (S.v500975 T) (S.v500975 T'))]

theorem w764300 (hw : S.v319415.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ w593988.w530770 w Θ)
    (r : S.v319415.v977017 (P₀ R) w Θ) (r' : S.v319415.v977017 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.v970510 w' T) (h' : S.v970510 w T') {c₀ c₁ : ℝ} (lo : S.v500975 T ≤ (S.v602423 Θ).step c₀)
    (hi' : (S.v500975 T ⊔ S.v500975 T') ⊓ (S.v602423 Θ).step c₁ ≤ S.v500975 T') {ι : Type} [Fintype ι]
    {u : ι → ℕ → ℕ} {g : ι → ℝ} (hu : ∀ f, (v921748.fin (u f)).v364617 R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f'))) :
    (∑ f, (v921748.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.v500975 T) (S.v500975 T') ≤
      ∑ f, S.v725453 (u f) (g f) T T' := by
  have h₂ := h.1.w314708 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith [w656627 hw hD hi r r' e h h' lo hi']

end v232698
end w357961.w075803

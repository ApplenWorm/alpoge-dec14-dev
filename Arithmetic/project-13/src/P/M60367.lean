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
  have h₁ : S.w469344 (S.v510590 T) z ≤ S.D (S.v510590 T) := hz _
  have h₂ := h.w316984
  rw [w760293]
  linarith

theorem v970510.v346282 (hz : S.v319415.Top (P₀ R) z) (h : S.v970510 z T) (h' : S.v970510 z T') :
    S.v970510 z (T ⊔ T') ∧ S.v970510 z (T ⊓ T') ∧ S.v759745 T T' = 0 := by
  have h₁ := h.1.w758450 h'.1 z
  have h₂ := (h.1.v479243 h'.1).w972374 hz
  have h₃ := (h.1.v467638 h'.1).w972374 hz
  have h₄ := h.1.w377772 h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.v479243 h'.1, by linarith⟩, ⟨h.1.v467638 h'.1, by linarith⟩, by linarith⟩

theorem w597430 (e : S.v319415.ν (P₀ R) w = S.v319415.ν (P₀ R) w') : S.v970510 w T ↔ S.v970510 w' T := by
  unfold v970510 w760293 w469344
  rw [e]

theorem w656627 (hw : S.v319415.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ w593988.w530770 w Θ)
    (r : S.v319415.v977017 (P₀ R) w Θ) (r' : S.v319415.v977017 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.v970510 w' T)
    (h' : S.v970510 w T') {c₀ c₁ : ℝ} (lo : S.v500975 T ≤ (S.v602423 Θ).step c₀)
    (hi' : (S.v500975 T ⊔ S.v500975 T') ⊓ (S.v602423 Θ).step c₁ ≤ S.v500975 T') :
    S.v759745 T T' ≤ (c₁ - c₀) * rel (S.v500975 T) (S.v500975 T') := by
  have up : ∀ {V : S.w599178}, S.w193074 V → S.w760293 (w ⊞ Θ) V ≤ w903466.w530770 (w560912.v777704 (S.v500975 V)) (S.v602423 Θ) := fun {V} hV => by
    have h₁ : S.w469344 (S.v510590 V) (w ⊞ Θ) ≤ S.D (S.v510590 V) + w593988.w530770 (S.v510590 V) Θ :=
      hw.v645221 w641762.1 w641762.2 hD hi (S.v510590 V)
    have h₂ := hV.w316984
    rw [w760293, ← hV.w792025]
    linarith
  have low : ∀ {v : S.X} {V : S.w599178}, S.v319415.v977017 (P₀ R) v Θ → S.v970510 v V →
      w903466.w530770 (w560912.v777704 (S.v500975 V)) (S.v602423 Θ) ≤ S.w760293 (v ⊞ Θ) V := fun {v V} hr hV => by
    have h₁ : S.w469344 (S.v510590 V) v + w593988.w530770 (S.v510590 V) Θ ≤ S.w469344 (S.v510590 V) (v ⊞ Θ) := hr _
    have h₂ := hV.2
    rw [w760293] at h₂ ⊢
    rw [← hV.1.w792025]
    linarith
  have h₁ := h.1.w758450 h'.1 (w ⊞ Θ)
  have h₂ := up (h.1.v479243 h'.1)
  have h₃ := up (h.1.v467638 h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := w560912.w493756 le_sup_right hi'
  have h₇ := w560912.w780691 (inf_le_left (b := S.v500975 T')) lo
  rw [e] at h₄
  rw [w620613] at h₂
  rw [w341674] at h₃
  rw [← w759258] at h₆
  rw [← rel] at h₇
  linarith

theorem w764300 (hw : S.v319415.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ w593988.w530770 w Θ)
    (r : S.v319415.v977017 (P₀ R) w Θ) (r' : S.v319415.v977017 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.v970510 w' T)
    (h' : S.v970510 w T') {c₀ c₁ : ℝ} (lo : S.v500975 T ≤ (S.v602423 Θ).step c₀)
    (hi' : (S.v500975 T ⊔ S.v500975 T') ⊓ (S.v602423 Θ).step c₁ ≤ S.v500975 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (v921748.fin (u f)).v364617 R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f'))) :
    (∑ f, (v921748.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.v500975 T) (S.v500975 T') ≤ ∑ f, S.v725453 (u f) (g f) T T' := by
  have h₁ := w656627 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.w314708 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith

end v232698
end w357961.w075803

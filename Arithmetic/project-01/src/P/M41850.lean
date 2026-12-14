import P.M12966

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)

namespace w788373

lemma w930468 {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma w746771 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : v088177 ι) (D W : ℕ) (P₀ : Prop)
    (hL : κ.w225876 W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.v798554 D W ∧ v190655 p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩, Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [v088177.v798554, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [v088177.v798554, h]
    · exact w930468 (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [v088177.v798554, h]

end w788373

open w788373 in
theorem w196170 : w788373 := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ hk w285542 hI
  obtain ⟨hxu, -, w410702⟩ := hC.w117456.2 f
  obtain ⟨hy0, -, -, -⟩ := w410702 j
  have hsize := hC.size
  have w432260 := hC.degree_lt
  have w689286 := hC.w849280.2.2.2.1 f
  obtain ⟨N, δ, w168020, w799798, hδ, hN⟩ := w746771 p (P.shape f) D W _ w689286 (by have := hC.w147500; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => w689286.1 l
      _ = (s + r) * W := by simp
  have w858299 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have w446003 : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have w570746 : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [w570746] at hk
  have hQ : Q ∈ w271546 p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, w731930 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.w113122.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have w736504 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.w113122.2.2.2 _ _ N w799798)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have w003287 : ∀ l a, z.u (P.shape f).real * P.w667821 z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) := by
    intro l a
    simp only [w308973.w667821]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have w054873 := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.w667821 z j f) w 𝔅 I hΓ (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ w736504 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) w003287 hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) w285542 hI
  rw [w168020] at w054873
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) w054873
  have hsub := (hL p K (m + 1) _ S (P.v493246 z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.v493246 z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end w439130.w078010

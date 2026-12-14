import P.M33989
import P.M54842
set_option autoImplicit false

noncomputable section
namespace w258468.w046367.W
open MvPolynomial IntermediateField Set w258468.w372792
open w803620 (ht)
open w955610 (w874281)
open w258468.W (w488775 E)
theorem w821554 {b c : ℕ → ℕ} {p q s a : ℕ} (w246440 : ∀ s, b s ≤ E p s) (cc : ∀ s, c s ≤ E q s) (e : a = s + s + (s + 2) * s ^ s) :
    w488775 7 (q + (p + (1 + 1 + 1 + 1)) + 1 + 1) s ((a + 1) * c (b a) + 1) := by
  have h : w488775 7 (0 + 1 + 1 + 1) s a := e ▸ w488775.add (w488775.add w488775.v570375 w488775.v570375) (w488775.mul (w488775.v639272 w488775.v570375) (w488775.pow w488775.v570375 w488775.v570375))
  exact w488775.v639272 (w488775.mul (w488775.mono (w488775.v639272 h) (by omega)) (w488775.v987712 (cc _) (w488775.v987712 (w246440 _) (w488775.mono h (by omega)))))
theorem v042171 (w844389 : w258468.W.w687109) (con : w258468.W.w538605) (w853816 : w258468.w273120) (w432474 : w258468.w195365) (w727134 : w258468.w525042) (lie : w258468.w518433) (w500014 : w258468.w485410) (w879383 : w258468.w412568) : w258468.W.w442759 := by
  obtain ⟨c₁, k₁, w844389⟩ := w844389
  obtain ⟨c₂, k₂, con⟩ := con
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ s, f s = s + s + (s + 2) * s ^ s := ⟨_, fun _ => rfl⟩
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, fun s => w488775.mono (w821554 k₁ k₂ (hf s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac un M hM x x1 top rel U hU
  obtain ⟨n, hn, y, w465623, w660904, hh, int⟩ := w853816 k K (Fin M) x
  have tb := v469795 w465623 top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (w000942 tb top w660904 hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, w982008, hN⟩ := w432474 k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => w014922 fun α => (w840270 _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => w803620.w647261 x O _).trans_eq (by simp)
  replace w982008 : N.totalDegree ≤ f s := w982008.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using w844389 (f s) k _ _ _ N cd w982008
  choose S Sc hS using fun δ => con (c₁ (f s)) k un (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => v842903 (Sc δ)
  have w760190 : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    w465623.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), w287700 k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      w287700 k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, w772004⟩ := v477196 (hU i).2
    rw [← hμ] at w772004
    obtain ⟨δ, dg⟩ := (w879383 k K fg _ ac ne _ y tb _).2.1 (w159714 (hU i).1)
    rw [← w772004] at dg ⊢
    obtain ⟨δ', le, h⟩ := v418731 w760190 (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans w982008)⟩, r), v796793 w760190 hN (im δ').le
      (fun x x' => w727134 k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, w842588, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, w842588, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact w842588.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, w842588, g, fun J => ?_⟩
  obtain ⟨φ, w425015, h⟩ := hg J
  refine ⟨φ, w425015, fun O b pd => ?_⟩
  have w280421 := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O w280421
  rwa [w397573 w500014, w397573 w500014, w747744, w747744, ← hh O w280421.1] at this
end w258468.w046367.W

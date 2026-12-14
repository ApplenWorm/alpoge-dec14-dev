module

public import P.M65327
public import P.M97679
public import P.M44888
public import P.M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v477383 w920300.w502244

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ}

theorem w659006 {Γ : Fin N × σ → Type} [∀ p, Fintype (Γ p)] (G : ∀ p, w889322 w (Γ p))
    (Z : w131897 → ∀ p, Γ p) (w512847 : w369767 Z) :
    (w889322.v361912 G).Y Z = (w889322.v361912 fun i : Fin N => w889322.v361912 fun α : σ => G (i, α)).Y fun o i α => Z o (i, α) := by
  obtain ⟨hU, hI⟩ := (w834876 (E := fun p o => Z o p)).mp w512847
  obtain ⟨K, hK, hmem, -⟩ := w525773 hI (x := fun p => (G p).Y fun o => Z o p)
    fun p => ⟨w755866 w.A.prod ((G p).mean _ (hU p)), (G p).fix _ (hU p)⟩
  show w381257 Finset.univ (fun p => (G p).Y fun o => Z o p) =
    w381257 Finset.univ fun i => w381257 Finset.univ fun α => (G (i, α)).Y fun o => Z o (i, α)
  have hswap := w870219 hK (fun p => (G p).Y fun o => Z o p) hmem
    (Prod.swap : σ × Fin N → Fin N × σ) Finset.univ fun i _ j _ h => Prod.swap_injective h
  rw [Finset.image_univ_of_surjective Prod.swap_surjective] at hswap
  exact hswap.symm.trans (w279415 hK (fun k : σ × Fin N => (G k.swap).Y fun o => Z o k.swap)
    fun k => hmem _)

theorem w955594 (N c : ℕ) {e : ℝ} (h0 : 0 ≤ e * Real.sqrt c) :
    Real.sqrt (∑ _i : Fin N, (e * Real.sqrt c) ^ 2) = e * Real.sqrt ((N * c : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem w102619 {sc : w816080} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : w889322 w (Box q)}
    {lo U δ : ℝ} (hN1 : 1 ≤ N) (hA : w648824.w974681 sc p y lo U δ) :
    w648824.w974681 sc (fun r : Fin N × σ => p r.2) (w486739 N y) lo U δ := by
  intro Q _ hQ w757490 J
  have w585466 : (Fintype.card (Fin N × σ) : ℝ) = ((N * Fintype.card σ : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hi : ∀ i : Fin N, Le w961946 (w889322.v361912 fun α => (J (i, α)).tow223076.tow889322) y
      (δ * Real.sqrt (Fintype.card σ)) := fun i =>
    hA (fun α => Q (i, α)) (fun α => hQ (i, α)) (fun α => w757490 (i, α)) fun α => J (i, α)
  have hpi := w465896.w361091 hi
  refine ⟨fun d => (Equiv.addRight fun r => ((d r).val : ZMod (Q r))).bijective, ?_⟩
  intro A X w611673
  let e : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ i : Fin N, ∀ α : σ, ZMod (Q (i, α))) × (Fin N → Box q)) :=
    { toFun := fun V => (fun i α => V.1 (i, α), fun i α => V.2 (i, α))
      invFun := fun W => (fun r => W.1 r.1 r.2, fun r => W.2 r.1 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      (∀ i : Fin N, (∀ α : σ, ZMod (Q (i, α))) × Box q) :=
    { toFun := fun V i => (fun α => V.1 (i, α), fun α => V.2 (i, α))
      invFun := fun W => (fun r => (W r.1).1 r.2, fun r => (W r.1).2 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) :=
    { toFun := fun V => (V.1 + fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      invFun := fun V => (V.1 - fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      left_inv := fun V => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun V => Prod.ext (sub_add_cancel _ _) rfl }
  have w020695 : w369767 A := w812984 (E := A) (E' := X) w611673
  have hact : w369767 fun o => w961946 (A o) (X o) := w812984 (E' := X) (w523873 w611673 g)
  have w378092 := ((w834876 (E := fun i o => ((fun α => A o (i, α)), fun α => X o (i, α)))).mp
    (w523873 w611673 e₂)).1 ⟨0, hN1⟩
  have h0 : 0 ≤ δ * Real.sqrt (Fintype.card σ) := dist_nonneg.trans ((hi ⟨0, hN1⟩).2 _ _ w378092)
  have key := hpi.2 (fun o i α => A o (i, α)) (fun o => w126839 N (X o)) (w523873 w611673 e)
  rw [w659006 _ A w020695, w659006 _ (fun o => w961946 (A o) (X o)) hact]
  exact key.trans_eq ((w955594 N _ h0).trans (by rw [w585466]))

end w920300.v468098.w784141

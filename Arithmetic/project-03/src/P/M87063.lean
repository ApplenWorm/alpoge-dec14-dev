module

public import P.M33392
public import P.M47759

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace v746865
open v747052.Sub
variable {A : v746865} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem w805911 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (v639631 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, w357961.v089970 A.M.W (w223589 ℚ e) z = fun k => z (e.symm k) :=
    w216599 e.symm _ (by simp [w223589]) fun k i hi => by simpa [w223589, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem w799330 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : w357961.v089970 A.M.W (w837720 ℚ (w788089 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [w830422, w788089, Sum.inr.injEq]
  rw [v205885, key]

private theorem w113936 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (w771921 S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, w357961.v089970 A.M.W (w837720 ℚ (w179921 ι κ)) z = fun i => z (.inl i) :=
    w216599 Sum.inl _ (by simp [w179921]) (by simp +contextual [w179921])
  simp only [v501117, key]

private def w818758 [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def w060668 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem w286600 [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (w818758 t).mulVec := by
  intro x y h
  funext i
  simpa [w818758, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem w557050 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (w060668 t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [w060668, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [w060668, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem w672750 [DecidableEq ι] : w837720 ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem w272664 [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    w357961.v089970 A.M.W (w837720 ℚ (w818758 t)) x = Sum.elim (w357961.v089970 A.M.W (w837720 ℚ t) x) x := by
  rw [w818758, w837720, Matrix.fromRows_map, w668979, ← w837720, ← w837720, w672750, v834731]

private theorem w943454 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    w357961.v089970 A.M.W (w837720 ℚ (w060668 t)) x =
      Sum.elim (w357961.v089970 A.M.W (w837720 ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : w837720 ℚ (w060668 t) = Matrix.fromBlocks (w837720 ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [w060668, Matrix.one_apply]
  rw [e, w458368, w680580, v834731, v834731, w237600, add_zero, sub_eq_add_neg]

private theorem w861597 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    w771921 (w373349 (w818758 t) S) = w373349 t S := by
  refine w998530 fun y => ?_
  rw [w113936]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, w272664]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [w272664, e]; rfl⟩⟩

private theorem w306170 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (w373349 (w060668 t) (w550236 S S')) = S ⊓ v747052.Sub.v663963 (w837720 ℚ t) S' := by
  refine w998530 fun x => ?_
  rw [w799330, v695908, v205885, v501117]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [w943454] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : w357961.v089970 A.M.W (w837720 ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (w357961.v089970 A.M.W (w837720 ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [w943454]
    simp

private theorem w133181 [DecidableEq ι] (S S' : A.M.Sub ι) :
    w373349 (Matrix.fromCols 1 1) (w550236 S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, w357961.v089970 A.M.W (w837720 ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [w837720, Matrix.fromCols_map, w015096, ← w837720, w672750, v834731, v834731]
  refine w998530 fun x => ?_
  rw [v041526, v501117]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem w782199 (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • w837720 ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

structure w940222 (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (w550236 S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (v639631 e S)
  w373349 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (w373349 g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  w771921 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (w771921 S)

namespace w940222
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : w940222 Q)
include hQ

theorem v943495 [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [w791961 (v746865.flat _) S] at this

theorem v510895 (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.w373349 (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.v943495 ⊥)
  rwa [v746865.w373349, v747052.Sub.v985778] at this

theorem w240504 (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : v746865.v639631 e (⊤ : A.M.Sub ι) = ⊤ := w998530 fun x => iff_of_true (w805911.2 (v900321 _)) (v900321 x)
  exact e' ▸ hQ.perm e h

theorem v857113 (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @w240504 _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.v943495 ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [w550236, w898956] at this
  exact hQ.w240504 (Equiv.optionEquivSumPUnit α).symm this

theorem w158359 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (v746865.w373349 t S) := by
  classical
  exact w861597 t S ▸ hQ.w771921 (hQ.w373349 _ (w286600 t) h)

theorem w911396 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ v747052.Sub.v663963 (w837720 ℚ t) S') := by
  classical
  exact w306170 t S S' ▸ hQ.flat (hQ.w373349 _ (w557050 t) (hQ.sum h h'))

theorem v526259 {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : v747052.v968609 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.v510895 ι
  | inf _ _ h h' =>
    have := hQ.w911396 1 h h'
    rwa [w672750, w814341] at this
  | sup _ _ h h' =>
    rw [← w133181]
    exact hQ.w158359 _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := w782199 t
    rw [w583701 hc]
    exact hQ.w158359 t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := w782199 t
    have := hQ.w911396 t' (hQ.v857113 _) h
    rwa [top_inf_eq, ← w956577 hc] at this
end w940222

end v746865
end w357961

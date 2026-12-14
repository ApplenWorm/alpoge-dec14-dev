import P.M19091
import P.M17472
import P.M61270

set_option autoImplicit false
noncomputable section
namespace w399838.w764516.w450164
open w581521 Matrix Module w581521.L w581521.w234091 w581521.E w581521.LT w581521.w209888.R
variable {F : ℕ → ℕ} (g : w265480 F) (lin : w424436.w013658 F)
include g lin

theorem v762676 {σ : Type} [Fintype σ] {n R : ℕ} (b : w524132 R) (c : Fintype.card σ ≤ R) (l : n ≤ R) {M : Matrix σ (Fin n) ℚ} (a : w424436.w943200 R M)
    {W : w508236 n} (w : w424436.w496833 R W) (i : ∀ x ∈ W, M *ᵥ x = 0 → x = 0) :
    ∃ B : Matrix (Fin n) σ ℚ, w424436.w943200 (F (F R)) B ∧ ∀ x ∈ W, B *ᵥ M *ᵥ x = x := by
  classical
  obtain ⟨f, hf⟩ := (M.mulVecLin.comp W.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x u => Subtype.ext (i x x.2 u))
  have k : ∀ (y : σ → ℚ) (x : w295602 n ℚ) (r : ℚ), ((fun p => ((M *ᵥ x) p : ℂ)) ⬝ᵥ fun p => (y p : ℂ)) = r ↔ y ⬝ᵥ M *ᵥ x = r := fun y x r => by
    rw [dotProduct_comm y]
    simp only [dotProduct]
    norm_cast
  choose y e s using fun j => (lin (F R) σ {x // x ∈ W ∧ w424436.w734571 R x} (of fun x p => ((M *ᵥ x.1) p : ℂ)) (fun x => (x.1 j : ℂ)) ⊥ (w424436.w774495 g b)
    (c.trans (w424436.w389279 g R)) (fun x p => w424436.w174985 (Rat.castHom ℂ) (w424436.w931953 g b ((Fintype.card_fin n).trans_le l) a x.2.2 p))
    fun x => w424436.w174985 (Rat.castHom ℂ) (x.2.2.mono (w424436.w389279 g R) j)).2 (LinearMap.toMatrix' (W.subtype.comp f) j) (funext fun x =>
      (k _ _ _).2 (congrFun ((LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun hf ⟨x.1, x.2.1⟩))) j))
  exact ⟨of y, s, fun x m => LinearMap.eqOn_span (f := (of y).mulVecLin.comp M.mulVecLin) (g := .id)
    (fun x u => funext fun j => (k _ _ _).1 (congrFun (e j) ⟨x, u⟩)) (w m)⟩

theorem v602423 (w924829 : w581521.F.w311857) (w497427 : w581521.F.w973823) (w485162 : w581521.F.w814132) (sp : w792789) (on : w174642.w242089) (dec : w424436.w493214 F) (w409519 : w424436.w262491 F) (w833695 : w424436.w744042 F) :
    w656155 (w733626 F) := fun D R s => by
  classical
  obtain ⟨m, w544947, H, π, _, d1, -, d2⟩ := dec D R s
  let p := fun j => ∃ g m, Nonempty (w174642.v748001 (H j).L (H j).y₀ g m)
  choose E ι _ _ e1 e2 w694113 w033666 using fun j : {j // ¬ p j} => w409519 (H j) _ (d1 j).1 (d1 j).2.1 j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  have hm := fun j => (d1 j).2.2.2.2.1
  have c : Fintype.card {j // ¬ p j} ≤ R := (Fintype.card_subtype_le _).trans ((Fintype.card_fin m).trans_le (w544947.trans s.2.1.1))
  have a : ∀ j, w424436.w943200 (F^[3] R) (ι j * π j) := fun j => w424436.w047662 g (w424436.w244288 g s.1 2) ((Fintype.card_fin _).trans_le
    ((d1 j).1.2.1.1.trans (w424436.up g R 1 2))) (w033666 j) (w424436.w943200.mono (w424436.up g R 1 2) (d1 j).2.2.1)
  obtain ⟨B, w747348, w583709⟩ := v762676 g lin (σ := Σ j, Fin (E j).n) (w424436.w244288 g s.1 3) (Fintype.card_sigma.trans_le ((Finset.sum_le_card_nsmul _ _
    (F^[2] R) fun j _ => (Fintype.card_fin _).trans_le ((e1 j).2.2.elim fun _ h => h.1.1.2.1.1)).trans ((w060607.v904578 (c.trans (w424436.up g R 0 2))
      le_rfl).trans (w424436.w578259 g (w424436.w244288 g s.1 2) (k := 1))))) (s.2.1.1.trans (w424436.up g R 0 3)) (M := of fun q => (ι q.1 * π q.1) q.2) (fun q => a q.1 q.2)
    (W := V ⊓ ⨅ j : {j // p j}, LinearMap.ker (π j).mulVecLin) (w424436.w496833.mono (w424436.up g R 1 3) ((w833695 D R _ ⊥ ⟨s.1, s.2.1⟩).2.1 fun x y u => ⟨by
      obtain ⟨v, h, w, k, rfl⟩ := Submodule.mem_sup.1 (v1.sup_eq_top.ge (Submodule.mem_top (x := x)))
      rw [w512220, add_mulVec, w605519 w, w860166.1 k y u.1, neg_zero, add_zero]
      exact (v3 _ (mem_connectedComponentIn D.mem)).1.1.2.1 v h y u.1, (Submodule.mem_iInf _).2 fun j => show π j *ᵥ _ = 0 by
        rw [mulVec_mulVec, (hm j).1, ← mulVec_mulVec, show π j *ᵥ y = 0 from (Submodule.mem_iInf _).1 u.2 j, mulVec_zero]⟩))
    fun a h u => v1.disjoint.le_bot ⟨h.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 h.2 ⟨j, c⟩) fun c =>
      (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
        ((finrank_fin_fun ℚ).trans (w694113 ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a (ι ⟨j, c⟩) (π j)).trans
          (funext fun i => congrFun u ⟨⟨j, c⟩, i⟩)))⟩
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => of fun i l => B i ⟨j, l⟩, c.trans (w424436.up g R 0 99), fun j =>
    ⟨w110854 (hm j) ⟨(w694113 j).2.2.1, (w694113 j).2.2.2.1⟩, (e2 j).mono (w424436.up g R 2 99), (a j).mono (w424436.up g R 3 99), fun i l => w747348.mono (w424436.up g R 5 99) i ⟨j, l⟩, _,
      (e1 j).mono (w424436.up g R 2 99), fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex w544947 a u => Eq.trans (funext fun i =>
        (Finset.sum_apply _ _ _).trans (Fintype.sum_sigma fun q : Σ j, Fin (E j).n => B i q * ((ι q.1 * π q.1) *ᵥ a) q.2).symm)
      (w583709 a ⟨(v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j => (w768470 w924829 w497427 w485162 sp (hm j) w544947).resolve_left (fun i => ?_) a u⟩)⟩
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := w182181 (U := U) (hm j) ex.1.1.1
  exact (w445198.1 ex).2.2 U le_rfl w544947.1.2 ex.1 (w.v331752 (U' := ⊤) i (fun _ _ => trivial) (w970353 on c w.1))

end w399838.w764516.w450164

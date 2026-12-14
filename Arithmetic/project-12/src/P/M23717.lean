module
public import P.M95491
public import P.M12741
import P.M95453
import P.M99724

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

structure v364617 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : w727035 p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < w025060 p γ γ

namespace w911996
variable (S : w911996 D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def w379132 (m d : ℕ) : W.M.F :=
  w381257 (Finset.range d) (fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m))) ⊞₂
    lam • w457746 W (w490805 (p ^ (m + 1)) ι d)

open Classical in
def w966821 (N : w943200 p m) : W.M.F :=
  if N.FG then S.w975828 γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → v663444 l ∈ N then S.w975828 γ ι (N ⊓ low p m h.choose) ⊞₂ S.w379132 γ lam ι m h.choose else 0

variable {γ lam ι} {N C : w943200 p m} {d : ℕ}
theorem w530185 (h : N.FG) : S.w966821 γ lam ι N = S.w975828 γ ι N := ite_eq_left h

variable [W.IsDense] (ok : v364617 p γ lam)
include ok

open w703576 w816222

omit ok in
private theorem w181536 (hγ : w727035 p γ) (m d : ℕ) :
    w521195 (w381257 (Finset.range d) fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m))) ∧
      v050344 (w886509 (w490805 (p ^ (m + 1)) ι d)) (w381257 (Finset.range d) fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m))) :=
  w122478 (fun l => w169297 S hγ (w575947 l) lam) d

private theorem w053397 (m d : ℕ) : w560912.w880964 (S.w975828 γ ι (low p m d)) (S.w379132 γ lam ι m d) ∧
    w521195 (S.w379132 γ lam ι m d) ∧ w964890 (w490805 (p ^ (m + 1)) ι d) (S.w379132 γ lam ι m d) ∧
    ∀ u, w964890 (w490805 (p ^ (m + 1)) ι d) u → lam * w530770 u (w851296 W (w886509 (w490805 (p ^ (m + 1)) ι d))) ≤
      w530770 u (S.w975828 γ ι (low p m d)) +
        w530770 u (w381257 (Finset.range d) fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m))) →
      w560912.w746031 (S.w975828 γ ι (low p m d)) (S.w379132 γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.w181536 (lam := lam) (ι := ι) ok.pf m d
  have := w315823 (B := .v114596 (w490805 (p ^ (m + 1)) ι d)) ⟨cN, w924746.2 (cF.w658189 (w866709 _))⟩
    (w924746.2 (w280326 S ok.pf le_rfl)) (w979680 S ok.pf ok.le d)
  simpa only [w379132, w803737, w924746, w983851] using this

theorem w358224 (m d : ℕ) : w560912.w880964 (S.w975828 γ ι (low p m d)) (S.w379132 γ lam ι m d) ∧ w521195 (S.w379132 γ lam ι m d) ∧
    w964890 (w490805 (p ^ (m + 1)) ι d) (S.w379132 γ lam ι m d) :=
  (S.w053397 ok m d).imp_right fun h => h.imp_right And.left

theorem w573650 (h : N ≤ low p m d) :
    w560912.w746031 (S.w975828 γ ι (low p m d)) (S.w379132 γ lam ι m d) (S.w975828 γ ι N) := by
  refine (S.w053397 ok m d).2.2.2 _ (w280326 S ok.pf h) ?_
  rw [w044525, S.w163710 ok.pf h, S.w977949 ok.pf ok.pf h, ← mul_assoc, ← w682223 ok.pf ok.le, add_mul]
  exact add_le_add_right (w404858 S ok.pf h) _

private theorem w192893 (h : v663444 d ∈ C) : S.w975828 γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.w379132 γ lam ι m (d + 1) =
    S.w975828 γ ι (C ⊓ low p m d) ⊞₂ S.w379132 γ lam ι m d := by
  have w677027 := w048431 S ok.pf ok.le (w575947 (ι := ι) (m := m) d)
  have f₁ := w796235 (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m d ≤ _)
  have f₂ := (S.w181536 (lam := lam) (ι := ι) ok.pf m d).2
  have w123209 := w280326 (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m (d + 1) ≤ _)
  have w442274 := (S.w181536 (lam := lam) (ι := ι) ok.pf m (d + 1)).2.w658189 (w866709 _)
  have flat : w517465 (insert d (Finset.range d)) fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m)) :=
    w526740 (Z := fun l => w357546 ι (v663444 l : w617383 p m)) (w609851 _) fun l _ => w169297 S ok.pf (w575947 l) lam
  have w885844 := (((w140289 _).1.box _ f₁ _ f₂).w658189 (w866709 _)).mono
    ((w079041 _ d).ge.trans' Finset.subset_union_left)
  have w908503 := ((w070183 _).1.smul lam _ ((w866599 (W := W) ⟨_, w866709 _⟩).w658189 (w866709 _))).mono
    ((w079041 (ι := ι) (p ^ (m + 1)) d).ge.trans' Finset.subset_union_right)
  rw [w379132, w379132, w032158 w123209 w442274, w032158 (f₁.w658189 (w866709 _)) (f₂.w658189 (w866709 _)),
    w837497 h, w681589 S ok.pf inf_le_right, Finset.range_add_one, flat.v354434 Finset.notMem_range_self,
    (w986775 (w189271 d) w677027.w252960 w677027.w350471 w677027.box w677027.fix w677027.fix' f₁ f₂).2.2,
    S.w117004 ok.pf ok.le (w575947 d), w308644, w661912 (lam • w851296 W _), ← w032158 w885844 w908503, ← w658576,
    w079041, ← w841144 (w951611 _ d)]

private theorem w739301 (h : ∀ l, d ≤ l → v663444 l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.w975828 γ ι (C ⊓ low p m d') ⊞₂ S.w379132 γ lam ι m d' = S.w975828 γ ι (C ⊓ low p m d) ⊞₂ S.w379132 γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.w192893 ok (h d' hd), ih]

theorem w710041 (h : ∀ l, d ≤ l → v663444 l ∈ C) :
    S.w966821 γ lam ι C = S.w975828 γ ι (C ⊓ low p m d) ⊞₂ S.w379132 γ lam ι m d := by
  have ex : ∃ d, ∀ l, d ≤ l → v663444 l ∈ C := ⟨d, h⟩
  rw [w966821, ite_eq_right (w415338.w333862 (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.w739301 ok ex.choose_spec (le_max_left _ d), S.w739301 ok h (le_max_right _ d)]

theorem w563457 (h : w480725 N) :
    w521195 (S.w966821 γ lam ι N) ∧ ∃ d, w964890 (w490805 (p ^ (m + 1)) ι d) (S.w966821 γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := w049001.1 h
    rw [S.w530185 h]
    exact ⟨(S.w342499 ok.pf h).1, d, w280326 S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨w224517, w252960, on⟩ := S.w358224 (ι := ι) ok m d
    rw [S.w710041 ok hd]
    refine ⟨?_, d, (w070183 _).1.box _ (w280326 S ok.pf inf_le_right) _ on⟩
    simpa using (w524001 w224517 ⟨(S.w342499 ok.pf (w458535 d)).1, _, w280326 S ok.pf le_rfl⟩ ⟨w252960, _, on⟩
      (S.w342499 ok.pf (w938530 (w458535 d) inf_le_right)).1 (S.w573650 ok inf_le_right) 1).2

private theorem w355368 (m d : ℕ) : S.w379132 γ lam ι m d ⊞₂ S.w975828 γ ι (low p m d) = 0 := (S.w358224 ok m d).1.symm

private theorem w464140 (h : N ≤ low p m d) :
    w903466.w478944 (S.w379132 γ lam ι m d) (S.w975828 γ ι (low p m d)) (S.w975828 γ ι N) :=
  ((S.w358224 ok m d).1.w083920.1 (S.w573650 ok h)).symm

private theorem w974062 (h : N ≤ low p m d) : w530770 (S.w975828 γ ι N) (S.w379132 γ lam ι m d) = -(w025060 p γ γ * w339841 N ⊥) := by
  rw [← S.w977949 ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.w464140 ok h)

omit ok [W.IsDense] in
private theorem w452378 (hN : N.FG) (hC : w415338 C) : ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → v663444 l ∈ C := by
  obtain ⟨d, hd⟩ := w049001.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (w491509 (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem w224736 {C' : w943200 p m} (hC : w415338 C) (hC' : w415338 C') :
    ∃ d, (∀ l, d ≤ l → v663444 l ∈ C) ∧ ∀ l, d ≤ l → v663444 l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem w256972 (hN : N.FG) (hC : w415338 C) :
    S.w966821 γ lam ι N ⊞₂ S.w966821 γ lam ι C = S.w966821 γ lam ι (N ⊔ C) ⊞₂ S.w966821 γ lam ι (N ⊓ C) := by
  obtain ⟨d, hd, w278090⟩ := w452378 hN hC
  have inf : N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup : N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.w530185 hN, S.w530185 (w938530 hN inf_le_left), S.w710041 ok w278090,
    S.w710041 ok fun l hl => Submodule.mem_sup_right (w278090 l hl), sup_inf_assoc_of_le _ hd,
    ← w903466.w478944.v084743 (S.w355368 ok m d) (S.w464140 ok hd) (S.w464140 ok inf_le_right),
    S.w807707 ok.pf hN (w938530 (w458535 d) inf_le_right), inf, w661912 (S.w975828 γ ι (N ⊔ _)),
    w903466.w478944.v084743 (S.w355368 ok m d) (S.w464140 ok (inf_le_left.trans hd)) (S.w464140 ok sup), w661912]

private theorem w976606 {C' : w943200 p m} (hC : w415338 C) (hC' : w415338 C') :
    S.w966821 γ lam ι C ⊞₂ S.w966821 γ lam ι C' = S.w966821 γ lam ι (C ⊔ C') ⊞₂ S.w966821 γ lam ι (C ⊓ C') := by
  obtain ⟨d, w278090, w860195⟩ := w224736 hC hC'
  have w224517 := S.w355368 (ι := ι) ok m d
  have two : ∀ {A A' : w943200 p m}, A ≤ low p m d → A' ≤ low p m d →
      (S.w975828 γ ι A ⊞₂ S.w379132 γ lam ι m d) ⊞₂ (S.w975828 γ ι A' ⊞₂ S.w379132 γ lam ι m d) =
        (S.w975828 γ ι A ⊞₂ S.w975828 γ ι A') ⊞₂ (S.w379132 γ lam ι m d ⊞₂ S.w379132 γ lam ι m d) := fun hA hA' =>
    (w114564.w556013 w224517 w224517 (S.w464140 ok hA) (S.w464140 ok hA') (S.w464140 ok hA) (S.w464140 ok hA')
      (w216329 w224517)).symm
  rw [S.w710041 ok w278090, S.w710041 ok w860195, S.w710041 ok fun l hl => Submodule.mem_sup_left (w278090 l hl),
    S.w710041 ok fun l hl => Submodule.mem_inf.2 ⟨w278090 l hl, w860195 l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, w080244 w278090 w860195, inf_inf_distrib_right,
    S.w807707 ok.pf (w938530 (w458535 d) inf_le_right) (w938530 (w458535 d) inf_le_right)]

private theorem w107468 (hN : N.FG) (hC : w415338 C) :
    w530770 (S.w966821 γ lam ι N) (S.w966821 γ lam ι C) = -(w025060 p γ γ * w339841 N C) := by
  obtain ⟨d, hd, w278090⟩ := w452378 hN hC
  rw [S.w530185 hN, S.w710041 ok w278090,
    w903466.w478944.w828581 (S.w355368 ok m d) (S.w464140 ok inf_le_right) (S.w464140 ok hd), S.w974062 ok hd,
    S.w251089 ok.pf hN (w938530 (w458535 d) inf_le_right), w791586 hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring

private theorem w871252 {C' : w943200 p m} (hC : w415338 C) (hC' : w415338 C') :
    w530770 (S.w966821 γ lam ι C) (S.w966821 γ lam ι C') = w025060 p γ γ * w339841 ⊤ (C ⊔ C') := by
  obtain ⟨d, w278090, w860195⟩ := w224736 hC hC'
  have w224517 := S.w355368 (ι := ι) ok m d
  have fg : ∀ A : w943200 p m, (A ⊓ low p m d).FG := fun _ => w938530 (w458535 d) inf_le_right
  have par : ∀ A : w943200 p m, w903466.w478944 (S.w379132 γ lam ι m d) (S.w975828 γ ι (low p m d)) (S.w975828 γ ι (A ⊓ low p m d)) :=
    fun _ => S.w464140 ok inf_le_right
  have self : w530770 (S.w379132 γ lam ι m d) (S.w379132 γ lam ι m d) = w025060 p γ γ * w339841 (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (w216329 w224517), w044525, S.w974062 ok le_rfl, neg_neg]
  rw [S.w710041 ok w278090, S.w710041 ok w860195, w903466.w478944.w828581 w224517 (par C') ((par C).box w224517 (w216329 w224517)),
    w044525, w044525 (_ ⊞₂ _), w903466.w478944.w828581 w224517 (par C) (par C'), w903466.w478944.w828581 w224517 (par C) (w216329 w224517),
    self, w044525 (S.w379132 γ lam ι m d), S.w974062 ok inf_le_right, S.w974062 ok inf_le_right,
    S.w251089 ok.pf (fg C') (fg C), w142290 fun l hl => Submodule.mem_sup_left (w278090 l hl), w080244 w278090 w860195,
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (w125596 (fg C) (fg C'))]
  ring

theorem w370950 : w199202 m (w025060 p γ γ) (S.w966821 γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.w530185 Submodule.fg_bot).trans (S.w953790 ok.pf)
  top := by
    rw [S.w710041 ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.w358224 ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.w530185 hN, S.w530185 hN', S.w530185 (hN.sup hN'), S.w530185 (w938530 hN inf_le_left), S.w807707 ok.pf hN hN']
    · exact S.w256972 ok hN hN'
    · rw [w661912, sup_comm, inf_comm, S.w256972 ok hN' hN]
    · exact S.w976606 ok hN hN'
  w361286 N N' hN hN' := by rw [S.w530185 hN, S.w530185 hN', S.w251089 ok.pf hN hN']
  w107468 N C hN hC := S.w107468 ok hN hC
  w871252 C C' hC hC' := S.w871252 ok hC hC'

end w911996
end w357961.w560388

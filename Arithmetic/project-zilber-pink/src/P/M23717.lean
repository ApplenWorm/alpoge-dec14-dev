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
    if h : ∃ d, ∀ l, d ≤ l → v663444 l ∈ N then
      S.w975828 γ ι (N ⊓ low p m h.choose) ⊞₂ S.w379132 γ lam ι m h.choose else 0

variable {γ lam ι} {N C : w943200 p m} {d : ℕ}

theorem w530185 (h : N.FG) : S.w966821 γ lam ι N = S.w975828 γ ι N := by
  simp [w966821, h]

variable [W.IsDense] (ok : v364617 p γ lam)
include ok

open w703576 w816222

private theorem w053397 (m d : ℕ) : w560912.w880964 (S.w975828 γ ι (low p m d)) (S.w379132 γ lam ι m d) ∧
    w521195 (S.w379132 γ lam ι m d) ∧ w964890 (w490805 (p ^ (m + 1)) ι d) (S.w379132 γ lam ι m d) ∧
    ∀ u, w964890 (w490805 (p ^ (m + 1)) ι d) u → lam * w530770 u (w851296 W (w886509 (w490805 (p ^ (m + 1)) ι d))) ≤
      w530770 u (S.w975828 γ ι (low p m d)) +
        w530770 u (w381257 (Finset.range d) fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m))) →
      w560912.w746031 (S.w975828 γ ι (low p m d)) (S.w379132 γ lam ι m d) u := by
  obtain ⟨hN, hF⟩ := w122478 (fun l => w169297 S ok.pf (w575947 (ι := ι) (m := m) l) lam) d
  have c := w315823 (B := w036615.v114596 (w490805 (p ^ (m + 1)) ι d))
    ⟨hN, w924746.2 (hF.w658189 (w866709 _))⟩ (w924746.2 (w280326 S ok.pf le_rfl))
    (w979680 S ok.pf ok.le d)
  simp only [w924746, w803737] at c
  exact c

theorem w358224 (m d : ℕ) : w560912.w880964 (S.w975828 γ ι (low p m d)) (S.w379132 γ lam ι m d) ∧
    w521195 (S.w379132 γ lam ι m d) ∧ w964890 (w490805 (p ^ (m + 1)) ι d) (S.w379132 γ lam ι m d) :=
  let ⟨o, n, l, _⟩ := S.w053397 ok m d
  ⟨o, n, l⟩

theorem w573650 (h : N ≤ low p m d) :
    w560912.w746031 (S.w975828 γ ι (low p m d)) (S.w379132 γ lam ι m d) (S.w975828 γ ι N) := by
  refine (S.w053397 ok m d).2.2.2 _ (w280326 S ok.pf h) ?_
  have e := w682223 ok.pf ok.le
  have hc := w404858 S ok.pf (lam := lam) (ι := ι) h
  rw [w044525, w163710 S ok.pf h, w251089 S ok.pf (w938530 (w458535 d) h) (w458535 d),
    inf_eq_left.2 h]
  linarith [congrArg (· * w339841 N ⊥) e]

private theorem w192893 (h : v663444 d ∈ C) :
    S.w975828 γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.w379132 γ lam ι m (d + 1) =
      S.w975828 γ ι (C ⊓ low p m d) ⊞₂ S.w379132 γ lam ι m d := by
  have hγ := ok.pf
  have e := w079041 (ι := ι) (p ^ (m + 1)) d
  have sub : w490805 (p ^ (m + 1)) ι d ⊆ w490805 (p ^ (m + 1)) ι (d + 1) := e ▸ Finset.subset_union_left
  have w257070 : w964890 (w490805 (p ^ (m + 1)) ι (d + 1)) (w851296 W (w886509 (w773382 (p ^ (m + 1)) ι {d}))) :=
    (w924746.1 (w036615.w208856 (w036615.v114596 _)).1).mono (e ▸ Finset.subset_union_right)
  have w731245 := w280326 S hγ (ι := ι) (inf_le_right : C ⊓ low p m d ≤ _)
  have w246440 := w122478 (fun l => w169297 S hγ (w575947 (ι := ι) (m := m) l) lam)
  have w690391 := (w246440 d).2.w658189 (w866709 _)
  unfold w379132
  rw [w032158 (w280326 S hγ inf_le_right) ((w246440 (d + 1)).2.w658189
      (w866709 _)), w032158 w731245 w690391, w841144 (w951611 _ d), ← w079041,
    w658576, w032158 (((w070183 _).1.box _ (w731245.mono sub) _ (w690391.mono sub)))
      ((w070183 _).1.smul _ _ w257070)]
  congr 1
  have du := w048431 S hγ ok.le (w575947 (ι := ι) (m := m) d)
  obtain ⟨𝒦, hK, mem⟩ := w526740 (s := Finset.range (d + 1))
    (Z := fun l => w357546 ι (v663444 l : w617383 p m)) (w609851 _) fun l _ => w169297 S hγ (w575947 l) lam
  rw [w837497 h, w681589 S hγ inf_le_right, Finset.range_add_one,
    w665105 hK Finset.notMem_range_self (Finset.range_add_one ▸ mem),
    (w986775 (w189271 d) du.w252960 du.w350471 du.box du.fix du.fix' (w796235 S hγ inf_le_right)
      (w246440 d).2).2.2,
    S.w117004 hγ ok.le (w575947 d), w308644, w661912]

private theorem w739301 (h : ∀ l, d ≤ l → v663444 l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.w975828 γ ι (C ⊓ low p m d') ⊞₂ S.w379132 γ lam ι m d' =
      S.w975828 γ ι (C ⊓ low p m d) ⊞₂ S.w379132 γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (S.w192893 ok (h k hk)).trans ih

theorem w710041 (h : ∀ l, d ≤ l → v663444 l ∈ C) :
    S.w966821 γ lam ι C = S.w975828 γ ι (C ⊓ low p m d) ⊞₂ S.w379132 γ lam ι m d := by
  have hex : ∃ d, ∀ l, d ≤ l → v663444 l ∈ C := ⟨d, h⟩
  unfold w966821
  split_ifs with h₁
  · exact absurd h₁ (w415338.w333862 (eventually_atTop.2 hex))
  rw [← S.w739301 ok hex.choose_spec (le_max_left _ d), S.w739301 ok h (le_max_right _ d)]

theorem w563457 (h : w480725 N) :
    w521195 (S.w966821 γ lam ι N) ∧ ∃ d, w964890 (w490805 (p ^ (m + 1)) ι d) (S.w966821 γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := w049001.1 h
    rw [S.w530185 h]
    exact ⟨(S.w342499 ok.pf h).1, d, w280326 S ok.pf hd⟩
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  obtain ⟨w224517, w252960, on⟩ := S.w358224 ok (ι := ι) m d
  have s := w524001 w224517 ⟨(S.w342499 ok.pf (w458535 d)).1, _, w280326 S ok.pf le_rfl⟩
    ⟨w252960, _, on⟩ (S.w342499 ok.pf (w938530 (w458535 d) inf_le_right)).1
    (S.w573650 ok (N := N ⊓ low p m d) inf_le_right) 1
  simp only [one_smul] at s
  rw [S.w710041 ok hd]
  exact ⟨s.2, d, (w070183 _).1.box _ (w280326 S ok.pf inf_le_right) _ on⟩

private theorem w355368 (m d : ℕ) : S.w379132 γ lam ι m d ⊞₂ S.w975828 γ ι (low p m d) = 0 :=
  (w661912 _ _).trans (S.w358224 ok m d).1

private theorem w464140 (h : N ≤ low p m d) :
    w903466.w478944 (S.w379132 γ lam ι m d) (S.w975828 γ ι (low p m d)) (S.w975828 γ ι N) :=
  w478944.symm (((S.w358224 ok m d).1.w584887 _).1 (S.w573650 ok h))

private theorem w974062 (h : N ≤ low p m d) :
    w530770 (S.w975828 γ ι N) (S.w379132 γ lam ι m d) = -(w025060 p γ γ * w339841 N ⊥) := by
  have := S.w464140 ok (ι := ι) h
  rw [w903466.w478944, w977949 S ok.pf ok.pf h] at this
  linarith

omit ok [W.IsDense] in
private theorem w452378 (hN : N.FG) (hC : w415338 C) :
    ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → v663444 l ∈ C := by
  obtain ⟨d, hd⟩ := w049001.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (w491509 (le_max_left _ _)),
    fun l hl => hd' l ((le_max_right _ _).trans hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem w224736 {C' : w943200 p m} (hC : w415338 C) (hC' : w415338 C') :
    ∃ d, (∀ l, d ≤ l → v663444 l ∈ C) ∧ ∀ l, d ≤ l → v663444 l ∈ C' := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 (hC.and hC')
  exact ⟨d, fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem w256972 (hN : N.FG) (hC : w415338 C) :
    S.w966821 γ lam ι N ⊞₂ S.w966821 γ lam ι C = S.w966821 γ lam ι (N ⊔ C) ⊞₂ S.w966821 γ lam ι (N ⊓ C) := by
  obtain ⟨d, w070265, w742565⟩ := w452378 hN hC
  have o := S.w355368 ok (ι := ι) m d
  have par := fun {B : w943200 p m} (hB : B ≤ low p m d) => S.w464140 ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have e : N ⊓ (C ⊓ low p m d) = N ⊓ C := by
    rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans w070265)]
  rw [S.w530185 hN, S.w710041 ok w742565, S.w710041 ok fun l hl => le_sup_right (a := N) (w742565 l hl),
    S.w530185 (w938530 hN inf_le_left), sup_inf_assoc_of_le _ w070265, ← w478944.v084743 o (par w070265) (par hA),
    w807707 S ok.pf hN (w938530 (w458535 d) hA), e]
  conv_rhs => rw [w661912, ← w478944.v084743 o (par (inf_le_left.trans w070265)) (par (sup_le w070265 hA))]
  rw [w661912 (S.w975828 γ ι (N ⊓ C))]

private theorem w976606 {C' : w943200 p m} (hC : w415338 C) (hC' : w415338 C') :
    S.w966821 γ lam ι C ⊞₂ S.w966821 γ lam ι C' = S.w966821 γ lam ι (C ⊔ C') ⊞₂ S.w966821 γ lam ι (C ⊓ C') := by
  obtain ⟨d, h, h'⟩ := w224736 hC hC'
  have o := S.w355368 ok (ι := ι) m d
  have par := fun {B : w943200 p m} (hB : B ≤ low p m d) => S.w464140 ok (ι := ι) hB
  have w076362 := fun {A A' : w943200 p m} (hA : A ≤ low p m d) (hA' : A' ≤ low p m d) =>
    w114564.w556013 o o (par hA) (par hA') (par hA) (par hA') (w216329 o)
  rw [S.w710041 ok h, S.w710041 ok h', S.w710041 ok fun l hl => le_sup_left (b := C') (h l hl),
    S.w710041 ok fun l hl => Submodule.mem_inf.2 ⟨h l hl, h' l hl⟩, w080244 h h',
    inf_inf_distrib_right,
    ← w076362 inf_le_right inf_le_right,
    w807707 S ok.pf (w938530 (w458535 d) inf_le_right) (w938530 (w458535 d) inf_le_right),
    w076362 (sup_le inf_le_right inf_le_right) (inf_le_left.trans inf_le_right)]

private theorem w107468 (hN : N.FG) (hC : w415338 C) :
    w530770 (S.w966821 γ lam ι N) (S.w966821 γ lam ι C) = -(w025060 p γ γ * w339841 N C) := by
  obtain ⟨d, w070265, w742565⟩ := w452378 hN hC
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  rw [S.w530185 hN, S.w710041 ok w742565, w478944.w828581 (S.w355368 ok m d) (S.w464140 ok hA)
      (S.w464140 ok w070265), w251089 S ok.pf hN (w938530 (w458535 d) hA), S.w974062 ok w070265,
    w791586 hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans w070265)]
  ring

omit ok [W.IsDense] in
private theorem w150775 {n n' x y : W.M.F} (o : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) :
    w530770 (x ⊞₂ n) (y ⊞₂ n) = w530770 x y + w530770 x n + w530770 y n + w530770 n n := by
  rw [w478944.w828581 o hy (hx.box o (w216329 o)), w044525 (x ⊞₂ n) y, w478944.w828581 o hx hy,
    w044525 (x ⊞₂ n) n, w478944.w828581 o hx (w216329 o), w044525 n x, w044525 y x]
  ring

private theorem w871252 {C' : w943200 p m} (hC : w415338 C) (hC' : w415338 C') :
    w530770 (S.w966821 γ lam ι C) (S.w966821 γ lam ι C') = w025060 p γ γ * w339841 ⊤ (C ⊔ C') := by
  obtain ⟨d, h, h'⟩ := w224736 hC hC'
  have o := S.w355368 ok (ι := ι) m d
  have par := fun {B : w943200 p m} (hB : B ≤ low p m d) => S.w464140 ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have hA' : C' ⊓ low p m d ≤ low p m d := inf_le_right
  have fg := fun {B : w943200 p m} (hB : B ≤ low p m d) => w938530 (w458535 d) hB
  have mod := congrArg (w025060 p γ γ * ·) (w125596 (fg hA) (fg hA'))
  rw [S.w710041 ok h, S.w710041 ok h', w150775 o (par hA) (par hA'), w251089 S ok.pf (fg hA) (fg hA'),
    S.w974062 ok hA, S.w974062 ok hA', w206583, ← (w098175 o).1, (S.w342499 ok.pf (w458535 d)).2.2,
    w142290 fun l hl => le_sup_left (b := C') (h l hl), w080244 h h']
  linarith

theorem w370950 : w199202 m (w025060 p γ γ) (S.w966821 γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.w530185 Submodule.fg_bot).trans (S.w953790 ok.pf)
  top := by
    rw [S.w710041 ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq, w661912]
    exact S.w355368 ok m 0
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.w530185 hN, S.w530185 hN', S.w530185 (hN.sup hN'), S.w530185 (w938530 hN inf_le_left)]
      exact w807707 S ok.pf hN hN'
    · exact S.w256972 ok hN hN'
    · rw [w661912, sup_comm, inf_comm]
      exact S.w256972 ok hN' hN
    · exact S.w976606 ok hN hN'
  w361286 N N' hN hN' := by rw [S.w530185 hN, S.w530185 hN', w251089 S ok.pf hN hN']
  w107468 _ _ := S.w107468 ok
  w871252 _ _ := S.w871252 ok

end w911996
end w357961.w560388

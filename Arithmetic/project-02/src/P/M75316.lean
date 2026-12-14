module
public import P.M23717
public import P.M04117
public import P.M99724
public import P.M03472
public import P.M61418

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime]

def v645221 (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) := ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem w775876 {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (v040221 p j x, v645221 p n j x) := by
  have pow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val : ∀ x : ZMod (p ^ n), (v645221 p n j x).val = x.val / p ^ j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low : x.val % p ^ j = y.val % p ^ j := by
    simpa only [v040221, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high : x.val / p ^ j = y.val / p ^ j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p ^ j), low, high, Nat.div_add_mod]

variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : w943200 p m}

abbrev w573943 (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : v642603 := v558972 (p ^ (m + 1)) (ι l)

def v926624 (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset v642603 := (w490805 (p ^ (m + 1)) ι d).erase (w573943 p m ι l)

omit [Fact p.Prime] in
theorem w606729 : Disjoint {w573943 p m ι l} (v926624 p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

omit [Fact p.Prime] in
theorem w809694 {k : ℕ} (hk : k < d) (ne : k ≠ l) : w573943 p m ι k ∈ v926624 p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (w188164.w957760.1 e)), w188164.w825548.2 ⟨k, hk, rfl⟩⟩

omit [Fact p.Prime] in
theorem w525340 (hl : l < d) : v926624 p m ι l d ∪ {w573943 p m ι l} = w490805 (p ^ (m + 1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (w188164.w825548.2 ⟨l, hl, rfl⟩)

omit [Fact p.Prime] in
theorem w108994 {I : Finset v642603} (h : w573943 p m ι l ∈ I) : DependsOn (w357546 ι (v663444 l : w617383 p m)) (I : Set v642603) := by
  rw [w357546, v663444, w037283]
  exact w188164.w418185 h

omit [Fact p.Prime] in
theorem w255252 {a : w617383 p m} (h : a ∈ hyp 1 l) : a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk

omit [Fact p.Prime] in
theorem w506720 (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (w475897 ι N) (v926624 p m ι l d : Set v642603) := fun ω ω' e => funext fun a => by
  simp only [w475897, w357546, v489398]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (w188164.w418185 (w809694 ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (w255252 (h' a.2))

theorem w305671 : (w036615.v114596 {w573943 p m ι l}).Is (w357546 ι (v663444 l : w617383 p m)) := by
  rw [w357546, v663444, w037283]
  exact w583069 (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt) _

theorem w884232 : w820074 (v663444 l : w617383 p m) := w601781 1 l

theorem w575947 : w369767 (w357546 ι (v663444 l : w617383 p m)) := w308142 w884232

variable {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0} (ok : v364617 p γ lam)
namespace w911996
include ok

theorem w059339 {n j : ℕ} (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : ∃ y, w521195 y ∧ v050344 E y ∧
    S.G γ n j E ⊞₂ y = lam • w851296 W E ∧
    ∀ j' ≤ j, lam * w530770 (S.G γ n j' E) (w851296 W E) ≤ w530770 (S.G γ n j' E) (S.G γ n j E) + w530770 (S.G γ n j' E) y := by
  have bij := w775876 (p := p) hj
  have two : w369767 (v908891 (v040221 p j ∘ E) (v645221 p n j ∘ E)) := w063112.w523873 hE (.ofBijective _ bij)
  obtain ⟨u₁, w188269, ind⟩ := w250976.1 two
  have co := S.w994413 ok.pf lam j
  have w824006 : w521195 (lam • w851296 W (v645221 p n j ∘ E)) := (w386961 w188269.1).smul lam
  have w461042 : v050344 (v645221 p n j ∘ E) (lam • w851296 W (v645221 p n j ∘ E)) := (w140289 _).1.smul lam _ (w866599 w188269.1)
  have low : ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (v040221 p j ∘ E) := fun j' h => by rw [← S.w122130 h hj]
  have w228972 := fun j' (h : j' ≤ j) => S.w907751 ok.pf h
  refine ⟨S.co γ lam j (v040221 p j ∘ E) ⊞₂ lam • w851296 W (v645221 p n j ∘ E),
    (w025576 ind (co.w252960 _ u₁) (co.eqv.v062926 u₁) w461042).2 w824006,
    (w140289 E).1.box _ ((co.eqv.v062926 u₁).mono (w063112.w733382 E _)) _ (w461042.mono (w063112.w733382 E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, w661912, w661912 (S.co _ _ _ _),
      ← (w408906 ind.symm w824006 w461042 (co.eqv.v062926 u₁) ((w228972 j le_rfl).eqv.v062926 u₁)).2, w661912 (S.co _ _ _ _),
      S.w117004 ok.pf ok.le u₁, ← w658576, w661912, ← (w878789 ind).1]
    exact congrArg _ (w715882 (w063112.w733382 E fun x => (v040221 p j x, v645221 p n j x))
      fun _ _ e => bij.1 e)
  · have lower := w828581 (S.G γ n j' E) (S.co γ lam j (v040221 p j ∘ E)) (lam • w851296 W (v645221 p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [w044525 _ (w851296 W E), S.w308441 ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.w724711 ok.pf ok.le h u₁, w145035 ind ((w228972 j' h).w252960 _ u₁) ((w228972 j' h).eqv.v062926 u₁) w461042] at lower
    linarith

theorem w291541 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    w560912.w880964 (S.G γ (m + 1) j (w357546 ι (v663444 l : w617383 p m))) o ∧ w521195 o ∧ w964890 {w573943 p m ι l} o ∧
      ∀ j' ≤ j, w560912.w746031 (S.G γ (m + 1) j (w357546 ι (v663444 l : w617383 p m))) o (S.G γ (m + 1) j' (w357546 ι (v663444 l : w617383 p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.w059339 ok hj (w575947 (ι := ι) (l := l))
  have on := fun j' (h : j' ≤ j) =>
    ((S.w907751 ok.pf (h.trans hj)).eqv.v062926 (w575947 (ι := ι) (l := l))).on w305671.ge
  obtain ⟨w224517, hN', w937026, w990904⟩ := w315823 ⟨hN, fix.on w305671.ge⟩ (on j le_rfl) (by rw [sum, w305671.top])
  refine ⟨_, w224517, hN', by simpa [w036615.w662836, w036615.v114596] using w937026, fun j' h => w990904 _ (on j' h) ?_⟩
  rw [w305671.top]
  exact prod j' h

theorem w877366 (hl : l < d) :
    (w381257 (Finset.range d) fun k => S.co γ lam (m + 1) (w357546 ι (v663444 k : w617383 p m))) =
      S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m)) ⊞₂
        w381257 ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (w357546 ι (v663444 k : w617383 p m)) := by
  have co := S.w994413 ok.pf lam (m + 1)
  obtain ⟨𝒦, flat, mem, -⟩ := w525773 (w834876.1 (w536483 (ι := ι) (1 : w234091 p m) d)).2
    (x := fun k : Fin d => S.co γ lam (m + 1) (w357546 ι (v663444 k : w617383 p m))) fun k => ⟨co.w252960 _ w575947, co.eqv.v062926 w575947⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact w665105 flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩

theorem w909524 (hl : l < d) (w278090 : ∀ k, d ≤ k → v663444 k ∈ N) (mem : v663444 l ∈ N) :
    w964890 (v926624 p m ι l d) (S.w966821 γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := v926624 p m ι l d
  set E := w357546 ι (v663444 l : w617383 p m)
  have w800936 : N₀.FG := w938530 (w458535 d) (inf_le_left.trans inf_le_right)
  have line : v642264 (v663444 l) (m + 1) ≤ N ⊓ low p m d := by
    rw [w103036, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl : IsCompl (v642264 (v663444 l : w617383 p m) (m + 1)) (hyp 1 l) := w103036 (v663444 l : w617383 p m) ▸ w546812 1 l
  have split : S.w975828 γ ι (N ⊓ low p m d) = S.G γ (m + 1) (m + 1) E ⊞₂ S.w975828 γ ι N₀ := by
    rw [← S.w930692 ok.pf w884232 le_rfl, S.w807707 ok.pf (w616680 _ _) w800936,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.w953790 ok.pf, w360789, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.w994413 ok.pf lam (m + 1)
  have top := S.w907751 ok.pf (le_refl (m + 1))
  have sum := S.w117004 ok.pf ok.le (w575947 (ι := ι) (l := l) (m := m))
  have w179931 : v050344 (w886509 J) (S.w975828 γ ι N₀) := (S.w342499 ok.pf w800936).2.1.mono
    (w114564.w106474 (w506720 (inf_le_left.trans inf_le_right) inf_le_right))
  set C := w381257 ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (w357546 ι (v663444 k : w617383 p m))
  have w986581 : v050344 (w886509 J) C := (w140289 _).1.w381257 fun k hk => (co.eqv.v062926 w575947).mono
    (w114564.w106474 (w108994
      (w809694 (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have w769438 : DependsOn E ({w573943 p m ι l} : Finset v642603) := w108994 (Finset.mem_singleton_self _)
  have ind : Indep E (w886509 J) := w188743 w769438 (w063112.w866709 J) w606729
  have o := ((w616543 (W := W) (w490805 (p ^ (m + 1)) ι d)).smul lam).symm
  have w012955 : ∀ {y : W.M.F}, v050344 E y → w964890 (w490805 (p ^ (m + 1)) ι d) y := fun h =>
    (h.w658189 w769438).mono (w525340 hl ▸ Finset.subset_union_right)
  have w176867 : ∀ {y : W.M.F}, v050344 (w886509 J) y → w964890 (w490805 (p ^ (m + 1)) ι d) y := fun h =>
    (h.w658189 (w063112.w866709 J)).mono (Finset.erase_subset _ _)
  have w403448 := fun {y : W.M.F} (h : w964890 (w490805 (p ^ (m + 1)) ι d) y) =>
    ((w616543 _).w305559 h.w990904 lam).symm
  have cone := (w070183 (X := W.M.F) (w490805 (p ^ (m + 1)) ι d)).1
  have w132694 := (w140289 _).1.box _ w179931 _ w986581
  have w130735 : v050344 E (lam • w851296 W E) := (w140289 _).1.smul lam _ (w866599 ⟨_, w769438⟩)
  have drop : w457746 W J = w851296 W E ⊞₂ w457746 W (w490805 (p ^ (m + 1)) ι d) := by
    rw [w841144 w606729.symm, w525340 hl, ← w305671.top]
    rfl
  rw [S.w710041 ok w278090, split, w379132, S.w877366 ok hl,
    ← o.w184614 (w403448 (cone.box _ (w012955 (top.eqv.v062926 w575947)) _ (w176867 w179931)))
      (w403448 (cone.box _ (w012955 (co.eqv.v062926 w575947)) _ (w176867 w986581))),
    (w986775 ind (top.w252960 _ w575947) (co.w252960 _ w575947) (sum ▸ (w386961 ⟨_, w769438⟩).smul lam)
      (top.eqv.v062926 w575947) (co.eqv.v062926 w575947) w179931 w986581).2.2, sum, w661912 (lam • w851296 W E),
    o.w184614 (w403448 (w176867 w132694)) (w403448 (w012955 w130735)), ← w658576, ← drop]
  exact (w070183 J).1.box _ (w132694.w658189 (w063112.w866709 J)) _
    ((w070183 J).1.smul lam _ (w114564.w732726 J))

theorem w536340 (h : w858603 1 l N) : ∃ d, w964890 (v926624 p m ι l d) (S.w966821 γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := w049001.1 fg
    exact ⟨d, S.w530185 fg ▸ (S.w342499 ok.pf fg).2.1.w658189 (w506720 hd le)⟩
  · obtain ⟨d, w278090, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.w909524 ok hl w278090 mem⟩

end w911996
end w357961.w560388

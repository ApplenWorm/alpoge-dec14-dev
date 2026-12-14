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

def v645221 (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) :=
  ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem w775876 {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (v040221 p j x, v645221 p n j x) := by
  have lt : ∀ x : ZMod (p ^ n), x.val / p ^ j < p ^ (n - j) := fun x =>
    Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' h]; exact x.val_lt)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ZMod.val_injective _ ?_, ?_⟩
  · have e₁ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.fst e)
    have e₂ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.snd e)
    rw [Nat.mod_eq_of_lt (lt x), Nat.mod_eq_of_lt (lt y)] at e₂
    rw [← Nat.div_add_mod x.val (p ^ j), ← Nat.div_add_mod y.val (p ^ j), e₁, e₂]
  · simp [← pow_add, Nat.add_sub_of_le h]
variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : w943200 p m}

abbrev w573943 (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : v642603 := v558972 (p ^ (m + 1)) (ι l)

def v926624 (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset v642603 :=
  (w490805 (p ^ (m + 1)) ι d).erase (w573943 p m ι l)

omit [Fact p.Prime] in
theorem w606729 : Disjoint {w573943 p m ι l} (v926624 p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
omit [Fact p.Prime] in
theorem w809694 {k : ℕ} (hk : k < d) (ne : k ≠ l) : w573943 p m ι k ∈ v926624 p m ι l d :=
  Finset.mem_erase.2
    ⟨fun e => ne (ι.injective (w188164.w957760.1 e)), w188164.w825548.2 ⟨k, hk, rfl⟩⟩
omit [Fact p.Prime] in
theorem w525340 (hl : l < d) : v926624 p m ι l d ∪ {w573943 p m ι l} = w490805 (p ^ (m + 1)) ι d := by
  rw [v926624, Finset.union_comm, ← Finset.insert_eq,
    Finset.insert_erase (w188164.w825548.2 ⟨l, hl, rfl⟩)]
omit [Fact p.Prime] in
theorem w108994 {I : Finset v642603} (h : w573943 p m ι l ∈ I) :
    DependsOn (w357546 ι (v663444 l : w617383 p m)) (I : Set v642603) := by
  simp only [w357546, v663444, w037283]
  exact w188164.w418185 h
omit [Fact p.Prime] in
private theorem w978653 : hyp (1 : w234091 p m) l = Finsupp.supported _ _ {l}ᶜ :=
  (Finsupp.supported_eq_span_single _ _).symm
omit [Fact p.Prime] in
theorem w255252 {a : w617383 p m} (h : a ∈ hyp 1 l) : a l = 0 :=
  (Finsupp.mem_supported' _ _).1 (w978653 ▸ h) l (by simp)
omit [Fact p.Prime] in
theorem w506720 (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (w475897 ι N) (v926624 p m ι l d : Set v642603) :=
  fun ω ω' e => funext fun a => w703576.w896041 ι subset_rfl fun n hn => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    exact e _ (w809694 ((Finsupp.mem_supported _ _).1 (h a.2) hk)
      fun e' => Finsupp.mem_support_iff.1 hk (e' ▸ w255252 (h' a.2)))
theorem w305671 : (w036615.v114596 {w573943 p m ι l}).Is (w357546 ι (v663444 l : w617383 p m)) := by
  simp only [w357546, v663444, w037283]
  exact w583069 (w151609.w176721 (p := p) (j := m)) _
theorem w884232 : w820074 (v663444 l : w617383 p m) :=
  w601781 1 l
theorem w575947 : w369767 (w357546 ι (v663444 l : w617383 p m)) :=
  w308142 w884232
variable {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  (ok : v364617 p γ lam)
namespace w911996
include ok

theorem w059339 {n j : ℕ} (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    ∃ y, w521195 y ∧ v050344 E y ∧
    S.G γ n j E ⊞₂ y = lam • w851296 W E ∧
    ∀ j' ≤ j, lam * w530770 (S.G γ n j' E) (w851296 W E) ≤
      w530770 (S.G γ n j' E) (S.G γ n j E) + w530770 (S.G γ n j' E) y := by
  have hγ := ok.pf
  obtain ⟨h₁, h₂, ind⟩ := w250976.1
    (show w369767 (v908891 (v040221 p j ∘ E) fun ω => v645221 p n j (E ω)) from
      hE.comp (w546029 (Equiv.ofBijective _ (w775876 hj))))
  have up : ∀ i ≤ j, S.G γ n i E = S.G γ j i (v040221 p j ∘ E) := fun i hi =>
    (congrFun (S.w122130 hi hj) E).symm
  have fU := (w140289 (fun ω => v645221 p n j (E ω))).1.smul lam _ (w866599 (W := W) h₂.1)
  have fN := (w386961 (W := W) h₂.1).smul lam
  have cN := (S.w994413 hγ lam j).w252960 _ h₁
  have w879939 := (S.w994413 hγ lam j).eqv.v062926 h₁
  refine ⟨_ ⊞₂ S.co γ lam j (v040221 p j ∘ E), (w025576 ind.symm fN fU w879939).2 cN,
    (w140289 E).1.box _ (v050344.mono fU fun _ _ e => congrArg (v645221 p n j) e) _
      (w879939.mono fun _ _ e => congrArg (v040221 p j) e), ?_,
    fun j' hj' => ?_⟩
  · rw [up j le_rfl, w661912,
      ← (w408906 ind.symm fN fU w879939 ((S.w907751 hγ le_rfl).eqv.v062926 h₁)).2,
      w661912 (S.co _ _ _ _), S.w117004 hγ ok.le h₁, w661912, ← w658576, ← (w878789 ind).1]
    exact congrArg _ (w715882 (fun _ _ e => by simp only [v908891, Function.comp, e])
      fun _ _ e => (w775876 hj).1 e)
  · have d := w145035 ind ((S.w907751 hγ hj').w252960 _ h₁) ((S.w907751 hγ hj').eqv.v062926 h₁) fU
    have c := S.w724711 hγ ok.le hj' h₁
    rw [← up j' hj'] at d c
    have b := w828581 (S.G γ n j' E) (lam • w851296 W fun ω => v645221 p n j (E ω))
      (S.co γ lam j (v040221 p j ∘ E))
    rw [w044525, S.w308441 hγ (hj'.trans hj) hE, S.gram γ γ n j' j E hγ hγ (hj'.trans hj) hj hE,
      min_eq_left hj']
    linarith
theorem w291541 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    w560912.w880964 (S.G γ (m + 1) j (w357546 ι (v663444 l : w617383 p m))) o ∧ w521195 o ∧ w964890 {w573943 p m ι l} o ∧
      ∀ j' ≤ j, w560912.w746031 (S.G γ (m + 1) j (w357546 ι (v663444 l : w617383 p m))) o
        (S.G γ (m + 1) j' (w357546 ι (v663444 l : w617383 p m))) := by
  have hB := w305671 (p := p) (m := m) (ι := ι) (l := l)
  have hE : w369767 (w357546 ι (v663444 l : w617383 p m)) := w575947
  obtain ⟨y, w603554, w393202, sum, w236842⟩ := S.w059339 ok hj hE
  have on : ∀ {x : W.M.F}, v050344 (w357546 ι (v663444 l : w617383 p m)) x → (w036615.v114596 {w573943 p m ι l}).w662836 x :=
    fun h => h.on hB.ge
  obtain ⟨w224517, w252960, w937026, w990904⟩ := w315823 ⟨w603554, on w393202⟩ (on ((S.w907751 ok.pf hj).eqv.v062926 hE))
    (by rw [hB.top]; exact sum)
  exact ⟨_, w224517, w252960, w703576.w924746.1 w937026, fun j' hj' =>
    w990904 _ (on ((S.w907751 ok.pf (hj'.trans hj)).eqv.v062926 hE)) (by rw [hB.top]; exact w236842 j' hj')⟩
theorem w877366 (hl : l < d) :
    (w381257 (Finset.range d) fun k => S.co γ lam (m + 1) (w357546 ι (v663444 k : w617383 p m))) =
      S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m)) ⊞₂
        w381257 ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (w357546 ι (v663444 k : w617383 p m)) := by
  have ind : w380137 fun k : Finset.range d => w357546 ι (v663444 k : w617383 p m) := by
    simpa [w357546, v663444, w037283] using (w834876.1
      (w750216 (w151609.w176721 (p := p) (j := m))
        ((Function.Embedding.subtype (· ∈ Finset.range d)).trans ι))).2
  exact (w703576.w526740 (Z := fun k => w357546 ι (v663444 k : w617383 p m)) ind fun k _ =>
    ⟨(S.w994413 ok.pf lam _).w252960 _ w575947, (S.w994413 ok.pf lam _).eqv.v062926 w575947⟩).erase
      (Finset.mem_range.2 hl)
theorem w909524 (hl : l < d) (w278090 : ∀ k, d ≤ k → v663444 k ∈ N) (mem : v663444 l ∈ N) :
    w964890 (v926624 p m ι l d) (S.w966821 γ lam ι N) := by
  have hd : w573943 p m ι l ∈ w490805 (p ^ (m + 1)) ι d := w188164.w825548.2 ⟨l, hl, rfl⟩
  have hE : w369767 (w357546 ι (v663444 l : w617383 p m)) := w575947
  have w544493 := w108994 hd
  have co := S.w994413 ok.pf lam (m + 1)
  have w910061 := S.w117004 ok.pf ok.le hE
  have hA : v642264 (v663444 l : w617383 p m) (m + 1) = Finsupp.supported _ _ {l} := by
    rw [v642264, Nat.sub_self, pow_zero, one_smul, Finsupp.supported_eq_span_single, Set.image_singleton]
  have hle : v642264 (v663444 l : w617383 p m) (m + 1) ≤ N ⊓ low p m d :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_inf.2
      ⟨N.smul_mem _ mem, (low p m d).smul_mem _ (Finsupp.single_mem_supported _ _ hl)⟩)
  have sup : v642264 (v663444 l : w617383 p m) (m + 1) ⊔ hyp 1 l ⊓ (N ⊓ low p m d) = N ⊓ low p m d := by
    rw [← sup_inf_assoc_of_le _ hle, hA, w978653, ← Finsupp.supported_union, Set.union_compl_self,
      Finsupp.supported_univ, top_inf_eq]
  have inf : v642264 (v663444 l : w617383 p m) (m + 1) ⊓ (hyp 1 l ⊓ (N ⊓ low p m d)) = ⊥ := by
    rw [hA, w978653, ← inf_assoc, ← Finsupp.supported_inter, Set.inter_compl_self,
      Finsupp.supported_empty, bot_inf_eq]
  have le' : hyp 1 l ⊓ (N ⊓ low p m d) ≤ low p m d := inf_le_right.trans inf_le_right
  have fg := w938530 (w458535 d) le'
  have w249014 := (S.w342499 (ι := ι) ok.pf fg).2.1.mono
    (w703576.w945478 (w506720 le' inf_le_left))
  have w953869 : v050344 (w886509 (v926624 p m ι l d)) (w381257 ((Finset.range d).erase l) _) :=
    (w140289 _).1.w381257 fun k hk => (co.eqv.v062926 w575947).mono (w703576.w945478
      (w108994 (w809694 (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk))))
  have w605166 := (S.w907751 ok.pf le_rfl).eqv.v062926 hE
  have w306582 := co.eqv.v062926 hE
  have w224517 := w586972 ((w661912 _ _).trans (w616543 (W := W) (w490805 (p ^ (m + 1)) ι d))) lam
  have par := fun {x : W.M.F} (h : w964890 (w490805 (p ^ (m + 1)) ι d) x) =>
    (w114564.w290553 h).symm.v391426 lam
  have lc := w249014.w658189 (w703576.w866709 _)
  have w635617 := w953869.w658189 (w703576.w866709 _)
  have pc := par (lc.mono (Finset.erase_subset _ _))
  have pB := par (w635617.mono (Finset.erase_subset _ _))
  have hF : w851296 W (w357546 ι (v663444 l : w617383 p m)) = w851296 W (w886509 {w573943 p m ι l}) := w305671.top.symm
  rw [S.w710041 ok w278090, ← sup, ← w360789 (S.w975828 γ ι (_ ⊔ _)), ← S.w953790 (ι := ι) (m := m) ok.pf,
    ← inf,
    ← S.w807707 (ι := ι) (N := v642264 (v663444 l : w617383 p m) (m + 1)) ok.pf (Submodule.fg_span_singleton _) fg,
    S.w930692 ok.pf w884232 le_rfl, w379132, S.w877366 ok hl,
    ← w478944.v084743 w224517 ((par (w605166.w658189 w544493)).box w224517 pc)
      ((par (w306582.w658189 w544493)).box w224517 pB),
    (w986775 (w188743 (w108994 (Finset.mem_singleton_self _))
      (w703576.w866709 _) w606729) ((S.w907751 ok.pf le_rfl).w252960 _ hE)
      (co.w252960 _ hE) (by rw [w910061]; exact (w386961 hE.1).smul lam)
      w605166 w306582 w249014 w953869).2.2, w910061, w661912 (lam • _),
    w478944.v084743 w224517 (pc.box w224517 pB) ((par ((w866599 (W := W) hE.1).w658189 w544493)).smul lam),
    hF, ← w658576, ← w525340 hl, ← w841144 w606729.symm]
  exact (w070183 _).1.box _ ((w070183 _).1.box _ lc _ w635617) _
    ((w070183 _).1.smul _ _ (w114564.w732726 _))
theorem w536340 (h : w858603 1 l N) : ∃ d, w964890 (v926624 p m ι l d) (S.w966821 γ lam ι N) := by
  rcases h with ⟨fg, hy⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := w049001.1 fg
    refine ⟨d, ?_⟩
    rw [S.w530185 fg]
    exact (S.w342499 ok.pf fg).2.1.w658189 (w506720 hd hy)
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    exact ⟨max d (l + 1), S.w909524 ok (lt_max_of_lt_right l.lt_succ_self)
      (fun k hk => hd k (le_of_max_le_left hk)) mem⟩
end w911996
end w357961.w560388

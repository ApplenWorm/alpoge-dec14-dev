module

public import P.M60767
import P.M12953

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w188164
variable {q : ℕ} {Γ Δ : Type}

theorem w514767 (g g' : w328301) (Z : w131897 → Γ) : w205776 (g * g') Z = w205776 g (w205776 g' Z) := rfl

theorem w957760 {a b : ℕ} : v558972 q a = v558972 q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
theorem w970262 (a b : ℕ) : w509575 a ≠ w431635 b := by
  change 2 * a ≠ 2 * b + 1
  omega

theorem w825548 {ι : ℕ ↪ ℕ} {d : ℕ} {n : v642603} : n ∈ w490805 q ι d ↔ ∃ l < d, v558972 q (ι l) = n := by
  simp [w490805]
theorem w141987 (d l : ℕ) : v558972 q (w431635 l) ∉ w490805 q w509575 d := fun h =>
  let ⟨m, _, e⟩ := w825548.1 h
  w970262 m l (w957760.1 e)
theorem w689074 {ι : ℕ ↪ ℕ} {I : Finset v642603} (h : ∀ l, v558972 q (ι l) ∉ I) (d : ℕ) : Disjoint I (w490805 q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := w825548.1 hn; e ▸ h l
theorem w277092 (d d' : ℕ) : Disjoint (w490805 q w509575 d) (w490805 q w431635 d') := w689074 (w141987 d) d'

theorem w418185 {I : Finset v642603} {l : ℕ} (h : v558972 q l ∈ I) : DependsOn (v724479 q l) (I : Set v642603) :=
  fun _ _ e => by rw [v724479, v724479, e _ h]

theorem w652189 (hq : 2 ≤ q) {g g' : w328301} {I : Finset v642603} (hg : Renaming g.1 I) (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, v558972 q l = n ∧ w205776 g (v724479 q l) = w205776 g' (v724479 q l)) : g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have w118672 : Setoid.ker (v724479 q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [w583069 hq l] at w118672
    exact w359708.w947243.1 w118672 _ (Finset.mem_singleton_self _)
  · exact (w359708.w741378.1 (hg.v308409.1 ω) n hn).trans (w359708.w741378.1 (hg'.v308409.1 ω) n hn).symm

theorem w664536 {ι : ℕ ↪ ℕ} {g : w328301} {a : ℕ →₀ ZMod q} {f : ℕ → w131897 → ZMod q}
    (h : ∀ l ∈ a.support, w205776 g (v724479 q (ι l)) = f l) :
    w205776 g (v489398 q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)

theorem w160262 [Fintype Γ] [Fintype Δ] {A : w131897 → Γ} {B : w131897 → Δ} (h : w369767 (v908891 A B)) : w369767 (v908891 B A) :=
  let ⟨hA, hB, hi⟩ := w250976.1 h
  w250976.2 ⟨hB, hA, hi.symm⟩
theorem w440379 [Fintype Γ] [AddCommGroup Γ] {A B : w131897 → Γ} (h : w369767 (v908891 A B)) :
    w369767 (v908891 (fun ω => A ω + B ω) B) :=
  let ⟨hA, hB, hi⟩ := w250976.1 h
  let ⟨hA', hi'⟩ := hi.w381272 hA Equiv.addRight
  w250976.2 ⟨hA', hB, hi'⟩
theorem w664926 [Fintype Γ] {A B : w131897 → Γ} (hA : w369767 A) (hB : w369767 B) : w294322 A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm

def both (q : ℕ) (s : Finset ℕ) : Finset v642603 := (s.image fun l => v558972 q (w509575 l)) ∪ s.image fun l => v558972 q (w431635 l)
theorem w986675 {s : Finset ℕ} {n : v642603} : n ∈ both q s ↔ ∃ l ∈ s, v558972 q (w509575 l) = n ∨ v558972 q (w431635 l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
theorem w346387 {g : w328301} {I : Finset v642603} (hg : Renaming g.1 I) {l : ℕ} (h : v558972 q l ∉ I) :
    w205776 g (v724479 q l) = v724479 q l :=
  Renaming.w238273 hg (Finset.disjoint_singleton_right.2 h) (w418185 (Finset.mem_singleton_self _))

def w085080 (q : ℕ) (s : Finset ℕ) (σ : w328301) : Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  w205776 σ (v724479 q (w509575 l)) = (fun ω => v724479 q (w509575 l) ω + v724479 q (w431635 l) ω) ∧ w205776 σ (v724479 q (w431635 l)) = v724479 q (w431635 l)
theorem w716440 {p j d : ℕ} {σ : w328301} : w473735 p j d σ ↔ w085080 (p ^ (j + 1)) (Finset.range d) σ := by
  simp only [w473735, w085080, Finset.mem_range]
  rfl

theorem w105570 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    w369767 (v908891 (fun ω (l : s) => v724479 q (w509575 l) ω) fun ω (l : s) => v724479 q (w431635 l) ω) := by
  have dep : ∀ ι : ℕ ↪ ℕ, DependsOn (fun ω (l : s) => v724479 q (ι l) ω)
      ((s.image fun l => v558972 q (ι l) : Finset v642603) : Set v642603) := fun ι _ _ e =>
    funext fun l => w418185 (Finset.mem_image_of_mem (fun l => v558972 q (ι l)) l.2) e
  refine w250976.2 ⟨w750216 hq ((Function.Embedding.subtype _).trans w509575),
    w750216 hq ((Function.Embedding.subtype _).trans w431635), w188743 (dep w509575) (dep w431635) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact w970262 a b (w957760.1 e).symm

theorem w630247 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, w085080 q s σ := by
  have E : ∀ l : s, DependsOn (v724479 q (w509575 l)) (both q s : Set v642603) := fun l =>
    w418185 (w986675.2 ⟨l, l.2, .inl rfl⟩)
  have O : ∀ l : s, DependsOn (v724479 q (w431635 l)) (both q s : Set v642603) := fun l =>
    w418185 (w986675.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (w664926 (w105570 hq s) (w440379 (w105570 hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩

namespace w085080
variable {s t : Finset ℕ} {σ σ' : w328301}

theorem w156784 (h : w085080 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    w205776 σ (v489398 q w509575 a) = fun ω => v489398 q w509575 a ω + v489398 q w431635 a ω := by
  rw [w664536 fun l hl => (h.2 l (ha hl)).1]
  simp only [v489398, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem w997334 (h : w085080 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) : w205776 σ (v489398 q w431635 a) = v489398 q w431635 a :=
  w664536 fun l hl => (h.2 l (ha hl)).2
end w085080

theorem w286819 (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : w666990 (ZMod q)) (l : ℕ) :
    w205776 (w687699 q ι g) (v724479 q (ι l)) = v489398 q ι (g.1 (Finsupp.single l 1)) := by
  rw [← w037283, w257700 ι hq]

theorem w085080.v473848 (hq : 2 ≤ q) {d : ℕ} {σ : w328301} (h : w085080 q (Finset.range d) σ) {g : w666990 (ZMod q)}
    (hg : w666990.w231743 g d) : σ * (w687699 q w509575 g * w687699 q w431635 g) = w687699 q w509575 g * w687699 q w431635 g * σ := by
  have w277091 := w480470 w509575 hq hg
  have w385167 := w480470 w431635 hq hg
  have r : Renaming (w687699 q w509575 g * w687699 q w431635 g).1 (both q (Finset.range d)) :=
    (w277091.mono Finset.subset_union_left).mul (w385167.mono Finset.subset_union_right)
  have w973137 : ∀ l < d, w205776 (w687699 q w509575 g * w687699 q w431635 g) (v724479 q (w509575 l)) = v489398 q w509575 (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [w514767, Renaming.w238273 w385167 (w277092 d d).symm (w418185 (w825548.2 ⟨l, hl, rfl⟩)),
        w286819 hq]
  have w736861 : ∀ l < d, w205776 (w687699 q w509575 g * w687699 q w431635 g) (v724479 q (w431635 l)) = v489398 q w431635 (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [w514767, w286819 hq, Renaming.w238273 w277091 (w277092 d d) (w968086 w431635 (hg.2 l hl))]
  refine w652189 hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := w986675.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [w514767, w973137 l hl', h.w156784 (hg.2 l hl'), w514767 _ σ, (h.2 l hl).1, ← w973137 l hl', ← w736861 l hl']
    rfl
  · rw [w514767, w736861 l hl', h.w997334 (hg.2 l hl'), w514767 _ σ, (h.2 l hl).2, w736861 l hl']

def v388146 (q d : ℕ) (n : v642603) : v642603 :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n
theorem w692542 {d l : ℕ} (h : l < d) : v388146 q d (v558972 q (w509575 l)) = v558972 q (w431635 l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
theorem w877981 {d l : ℕ} (h : l < d) : v388146 q d (v558972 q (w431635 l)) = v558972 q (w509575 l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l + 1 < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2 * l + 1) % 2 = 0
  omega
theorem w034662 (d : ℕ) (n : v642603) : (v388146 q d n).1 = n.1 := by
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d
  · rw [show v388146 q d n = _ from ite_eq_left h]
  · rw [show v388146 q d n = _ from ite_eq_right h]
theorem w330695 {d : ℕ} {n : v642603} (h : n ∉ both q (Finset.range d)) : v388146 q d n = n := by
  refine ite_eq_right fun hn => h (w986675.2 ⟨n.2 / 2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) + 1 = n.2; omega))
theorem w265889 (q d : ℕ) : Function.Involutive (v388146 q d) := fun n => by
  by_cases hn : n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := w986675.1 hn <;> rw [Finset.mem_range] at hl
    · rw [w692542 hl, w877981 hl]
    · rw [w877981 hl, w692542 hl]
  · rw [w330695 hn, w330695 hn]

theorem w409774 (hq : 2 ≤ q) (d : ℕ) : ∃ τ : w328301,
    (∀ g : w666990 (ZMod q), w666990.w231743 g d → τ * w687699 q w509575 g = w687699 q w431635 g * τ) ∧ ∀ l < d,
      (w253013 {v558972 q (w509575 l)}).move τ.1 = w253013 {v558972 q (w431635 l)} ∧ (v187697 {v558972 q (w509575 l)}).move τ.1 = v187697 {v558972 q (w431635 l)} := by
  obtain ⟨t, ht, w185648, move⟩ := w820164 (w265889 q d).toPerm
    (fun n => congrArg (· + 2) (w034662 d n)) _ fun _ => w330695
  let τ : w328301 := ⟨t, _, ht⟩
  have co : ∀ {a b}, v388146 q d (v558972 q a) = v558972 q b → w205776 τ (v724479 q a) = v724479 q b := fun {a b} e => funext fun ω => by
    have := w185648 (t.symm ω) (v558972 q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n : ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have w277091 := w480470 w509575 hq hg
    have w385167 := w480470 w431635 hq hg
    refine w652189 hq (ht.mul (w277091.mono Finset.subset_union_left)) ((w385167.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := w986675.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [w514767, w514767, co (w692542 hl), w286819 hq, w286819 hq]
      exact w664536 fun m hm => co (w692542 (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [w514767, w514767, w346387 w277091 (w141987 d l), co (w877981 hl),
        Renaming.w238273 w385167 (w277092 d d).symm (w418185 (w825548.2 ⟨l, hl, rfl⟩))]
  · have := move {v558972 q (w509575 l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, w692542 hl] at this

end w357961.w080701.w188164

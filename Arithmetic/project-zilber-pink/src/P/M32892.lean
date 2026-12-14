module

public import P.M48059

import P.M12953

namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w192030 w664926)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w968086 w066047 w266480 w374223)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter

open scoped BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w188164
open _root_.w357961 _root_.w357961.w080701

variable {q : ℕ} {Γ Δ : Type}

private theorem w851228 {hq : 2 ≤ q} {l : ℕ} {ω ω' : w131897} :
    v724479 q l ω = v724479 q l ω' ↔ ω (v558972 q l) = ω' (v558972 q l) := by
  have lt : ∀ ω : w131897, (ω (v558972 q l) : ℕ) < q := fun ω =>
    (ω (v558972 q l)).2.trans_eq (Nat.sub_add_cancel hq)
  rw [v724479, v724479, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt
      (lt ω'), Fin.val_inj]

theorem w514767 (g g' : w328301) (Z : w131897 → Γ) : w205776 (g * g') Z = w205776 g (w205776 g' Z) := rfl

theorem w957760 {a b : ℕ} : v558972 q a = v558972 q b ↔ a = b := ⟨congrArg Prod.snd, congrArg _⟩

theorem w970262 (a b : ℕ) : w509575 a ≠ w431635 b := by change 2 * a ≠ 2 * b + 1; omega

theorem w825548 {ι : ℕ ↪ ℕ} {d : ℕ} {n : v642603} :
    n ∈ w490805 q ι d ↔ ∃ l < d, v558972 q (ι l) = n := by
  simp [w490805, Finset.mem_image, Finset.mem_range]

theorem w141987 (d l : ℕ) : v558972 q (w431635 l) ∉ w490805 q w509575 d := fun h => by
  obtain ⟨m, -, e⟩ := w825548.1 h; exact w970262 m l (w957760.1 e)

private theorem w711804 (d l : ℕ) : v558972 q (w509575 l) ∉ w490805 q w431635 d := fun h => by
  obtain ⟨m, -, e⟩ := w825548.1 h; exact w970262 l m (w957760.1 e).symm

theorem w689074 {ι : ℕ ↪ ℕ} {I : Finset v642603} (h : ∀ l, v558972 q (ι l) ∉ I) (d : ℕ) :
    Disjoint I (w490805 q ι d) :=
  Finset.disjoint_right.2 fun _ hn => by obtain ⟨l, -, rfl⟩ := w825548.1 hn; exact h l

theorem w277092 (d d' : ℕ) : Disjoint (w490805 q w509575 d) (w490805 q w431635 d') :=
  w689074 (fun l => w141987 d l) d'

theorem w418185 {I : Finset v642603} {l : ℕ} (h : v558972 q l ∈ I) : DependsOn (v724479 q l)
    (I : Set v642603) :=
  fun _ _ e => by simp only [v724479, e _ h]

theorem w652189 (hq : 2 ≤ q) {g g' : w328301} {I : Finset v642603} (hg : Renaming g.1 I)
    (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, v558972 q l = n ∧ w205776 g (v724479 q l) = w205776 g' (v724479 q l)) : g = g' := by
  have off : ∀ {k : w328301}, Renaming k.1 I → ∀ ω, ∀ n ∉ I, k.1.symm ω n = ω n :=
    fun {k} hk ω n hn =>
    congrFun (Renaming.w238273 hk (Finset.disjoint_singleton_right.2 hn) (Z := fun ω : w131897 => ω n)
      (fun x y hxy => hxy n (by simp))) ω
  have e : g.1.symm = g'.1.symm := by
    refine Equiv.ext fun ω => funext fun n => ?_
    by_cases hn : n ∈ I
    · obtain ⟨l, rfl, hl⟩ := h n hn
      exact (w851228 (hq := hq)).1 (congrFun hl ω)
    · rw [off hg ω n hn, off hg' ω n hn]
  exact Subtype.ext (by simpa using congrArg Equiv.symm e)

theorem w664536 {ι : ℕ ↪ ℕ} {g : w328301} {a : ℕ →₀ ZMod q} {f : ℕ → w131897 → ZMod q}
    (h : ∀ l ∈ a.support, w205776 g (v724479 q (ι l)) = f l) :
    w205776 g (v489398 q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => show (a.sum fun l c => c * v724479 q (ι l) (g.1.symm ω)) = _ from
    Finsupp.sum_congr fun l hl => by rw [← h l hl]; rfl

theorem w160262 [Fintype Γ] [Fintype Δ] {A : w131897 → Γ} {B : w131897 → Δ}
    (h : w369767 (v908891 A B)) : w369767 (v908891 B A) :=
  w063112.w523873 h (Equiv.prodComm Γ Δ)

theorem w440379 [Fintype Γ] [AddCommGroup Γ] {A B : w131897 → Γ} (h : w369767 (v908891 A B)) :
    w369767 (v908891 (fun ω => A ω + B ω) B) :=
  w063112.w523873 h
    ⟨fun x => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩

theorem w664926 [Fintype Γ] {A B : w131897 → Γ} (hA : w369767 A) (hB : w369767 B) : w294322 A B :=
  w063112.w664926 hA hB

def both (q : ℕ) (s : Finset ℕ) : Finset v642603 :=
  (s.image fun l => v558972 q (w509575 l)) ∪ s.image fun l => v558972 q (w431635 l)

theorem w986675 {s : Finset ℕ} {n : v642603} :
    n ∈ both q s ↔ ∃ l ∈ s, v558972 q (w509575 l) = n ∨ v558972 q (w431635 l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]

theorem w346387 {g : w328301} {I : Finset v642603} (hg : Renaming g.1 I) {l : ℕ}
    (h : v558972 q l ∉ I) :
    w205776 g (v724479 q l) = v724479 q l :=
  Renaming.w238273 hg (Finset.disjoint_singleton_right.2 h)
      (w418185 (Finset.mem_singleton_self _))

private theorem w763435 (d : ℕ) :
    w490805 q w509575 d ⊆ both q (Finset.range d) ∧ w490805 q w431635 d ⊆ both q (Finset.range d) := by
  constructor <;> intro _ hn <;> obtain ⟨l, hl, rfl⟩ := w825548.1 hn <;>
    exact w986675.2 ⟨l, by simpa using hl, by simp⟩

def w085080 (q : ℕ) (s : Finset ℕ) (σ : w328301) : Prop :=
  Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  w205776 σ (v724479 q (w509575 l)) = (fun ω => v724479 q (w509575 l) ω + v724479 q (w431635 l) ω) ∧
    w205776 σ (v724479 q (w431635 l)) = v724479 q (w431635 l)

theorem w716440 {p j d : ℕ} {σ : w328301} :
    w473735 p j d σ ↔ w085080 (p ^ (j + 1)) (Finset.range d) σ := by
  have e : w490805 (p ^ (j + 1)) w509575 d ∪ w490805 (p ^ (j + 1)) w431635 d =
      both (p ^ (j + 1)) (Finset.range d) := by
    ext n; simp only [Finset.mem_union, w825548, w986675, Finset.mem_range]; grind
  simp only [w473735, w085080, e, Finset.mem_range]

theorem w105570 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    w369767 (v908891 (fun ω (l : s) => v724479 q (w509575 l) ω) fun ω (l : s) => v724479 q (w431635 l) ω) := by
  let i : s ⊕ s ↪ ℕ := ⟨Sum.elim (fun l => w509575 l) fun l => w431635 l,
    (w509575.injective.comp Subtype.val_injective).sumElim (w431635.injective.comp Subtype.val_injective)
      fun a b => w970262 a b⟩
  exact w063112.w523873 (w750216 hq i) (Equiv.sumArrowEquivProdArrow _ _ _)

private def w430807 (q : ℕ) (s : Finset ℕ) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ℕ →₀ ZMod q :=
  ∑ l ∈ s, (Finsupp.lapply (2 * l)).smulRight (Finsupp.single (2 * l + 1) 1)

private theorem w984686 {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    w430807 q s x = ∑ l ∈ s, x (2 * l) • Finsupp.single (2 * l + 1) (1 : ZMod q) := by
  simp [w430807]

private theorem w160918 {s : Finset ℕ} (x : ℕ →₀ ZMod q) : w430807 q s (w430807 q s x) = 0 := by
  have h : ∀ a b : ℕ, (2 * a + 1 = 2 * b) ↔ False := fun a b => iff_false_intro (by omega)
  simp [w984686, h]

private theorem w509873 {s : Finset ℕ} {m : ℕ} (h : ∀ l ∈ s, m ≠ 2 * l) :
    w430807 q s (Finsupp.single m 1) = 0 := by
  rw [w984686]; exact Finset.sum_eq_zero fun l hl => by simp [h l hl]

private theorem w263287 {s : Finset ℕ} {l : ℕ} (hl : l ∈ s) :
    w430807 q s (Finsupp.single (2 * l) 1) = Finsupp.single (2 * l + 1) 1 := by
  rw [w984686,
    Finset.sum_eq_single l (fun b _ hb => by simp [Finsupp.single_apply]; omega) (absurd hl)]
  simp

private def w846859 (q : ℕ) (s : Finset ℕ) : w666990 (ZMod q) :=
  ⟨LinearEquiv.ofLinearMap (1 + w430807 q s) (1 - w430807 q s)
    (LinearMap.ext fun x => by simp [w160918]) (LinearMap.ext fun x => by simp [w160918]),
    Filter.eventually_atTop.2 ⟨2 * s.sup id + 1, fun n hn => by
      have h : ∀ l ∈ s, n ≠ 2 * l := fun l hl => by
        have := Finset.le_sup (f := id) hl; simp only [id] at this; omega
      simp [w509873 h]⟩⟩

private theorem w123474 {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    (w846859 q s).1 x = x + w430807 q s x := rfl

theorem w630247 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, w085080 q s σ := by
  let ι := Function.Embedding.refl ℕ
  let g := w846859 q s
  let T := s.image (fun l => 2 * l) ∪ s.image (fun l => 2 * l + 1)
  have hc : ∀ m, v724479 q m = v489398 q ι (Finsupp.single m 1) := fun m => (w037283 ι m).symm
  have hfix : ∀ m ∉ T, g.1 (Finsupp.single m 1) = Finsupp.single m 1 := fun m hm => by
    rw [w123474, w509873 fun l hl e => hm (by simp [T, e, hl]), add_zero]
  have hsupp : ∀ m ∈ T, (g.1 (Finsupp.single m 1)).support ⊆ T := fun m hm => by
    rcases Finset.mem_union.1 hm with h | h <;> obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    · rw [w123474, w263287 hl]
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
        refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ?_)
      all_goals simp [T, hl]
    · rw [w123474, w509873 (m := 2 * l + 1) fun l' _ => by omega, add_zero]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)
  have hT : T.image (fun m => v558972 q (ι m)) ⊆ both q s := by
    simp only [T, Finset.image_union, Finset.image_image]; exact subset_rfl
  refine ⟨w687699 q ι g, Renaming.mono (w374223 ι hq hfix) (Finset.union_subset hT
    ((Finset.image_subset_image (Finset.biUnion_subset.2 hsupp)).trans hT)),
    fun l hl => ⟨?_, ?_⟩⟩
  · rw [hc (w509575 l), w257700 ι hq, show w509575 l = 2 * l from rfl, w123474,
      w263287 hl, w964112,
      w037283, w037283]
    rfl
  · rw [hc (w431635 l), w257700 ι hq, show w431635 l = 2 * l + 1 from rfl, w123474,
      w509873 (m := 2 * l + 1) fun l' _ => by omega, add_zero, w037283]

namespace w085080

variable {s t : Finset ℕ} {σ σ' : w328301}

theorem w156784 (h : w085080 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    w205776 σ (v489398 q w509575 a) = fun ω => v489398 q w509575 a ω + v489398 q w431635 a ω := by
  funext ω
  simp only [w205776, Function.comp, v489398, Finsupp.sum, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).1 ω)

theorem w997334 (h : w085080 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    w205776 σ (v489398 q w431635 a) = v489398 q w431635 a := by
  funext ω
  simp only [w205776, Function.comp, v489398, Finsupp.sum]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).2 ω)

end w085080

theorem w286819 (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : w666990 (ZMod q)) (l : ℕ) :
    w205776 (w687699 q ι g) (v724479 q (ι l)) = v489398 q ι (g.1 (Finsupp.single l 1)) := by
  rw [← w037283 ι l, w257700 ι hq]

theorem w085080.v473848 (hq : 2 ≤ q) {d : ℕ} {σ : w328301} (h : w085080 q (Finset.range d) σ)
    {g : w666990 (ZMod q)}
    (hg : w666990.w231743 g d) : σ * (w687699 q w509575 g * w687699 q w431635 g) = w687699 q w509575 g * w687699 q w431635 g * σ := by
  have hE := w480470 w509575 hq hg
  have hO := w480470 w431635 hq hg
  have w541621 : ∀ l, w205776 (w687699 q w431635 g) (v724479 q (w509575 l)) = v724479 q (w509575 l) :=
    fun l => w346387 hO (w711804 d l)
  have w575181 : ∀ l, w205776 (w687699 q w509575 g) (v724479 q (w431635 l)) = v724479 q (w431635 l) :=
    fun l => w346387 hE (w141987 d l)
  have w153635 : ∀ l < d, w205776 (w687699 q w509575 g) (v489398 q w431635 (g.1 (Finsupp.single l 1))) =
      v489398 q w431635 (g.1 (Finsupp.single l 1)) := fun l hl =>
    Renaming.w238273 hE (w277092 d d) (w968086 w431635 (hg.2 l hl))
  have sub := w763435 (q := q) d
  have w185150 := Renaming.mul (hE.mono sub.1) (hO.mono sub.2)
  refine w652189 hq (Renaming.mul h.1 w185150) (Renaming.mul w185150 h.1) fun n hn => ?_
  obtain ⟨l, hl, rfl | rfl⟩ := w986675.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [w514767] <;>
    have hl' := Finset.mem_range.1 hl
  · have vadd : ∀ (k : w328301) (Z Z' : w131897 → ZMod q),
        w205776 k (fun ω => Z ω + Z' ω) = fun ω => w205776 k Z ω + w205776 k Z' ω :=
      fun _ _ _ => rfl
    rw [w541621, w286819 hq, h.w156784 (hg.2 l hl'), (h.2 l hl).1, vadd, vadd, w541621, w286819
        hq, w286819 hq,
      w153635 l hl']
  · rw [w286819 hq, w153635 l hl', h.w997334 (hg.2 l hl'), (h.2 l hl).2, w286819 hq,
      w153635 l hl']

def v388146 (q d : ℕ) (n : v642603) : v642603 :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n

theorem w692542 {d l : ℕ} (h : l < d) : v388146 q d (v558972 q (w509575 l)) = v558972 q (w431635 l) := by
  simp only [v388146, v558972, show w509575 l = 2 * l from rfl, show w431635 l = 2 * l + 1 from rfl]
  simp [show 2 * l < 2 * d by omega]; rfl

theorem w877981 {d l : ℕ} (h : l < d) : v388146 q d (v558972 q (w431635 l)) = v558972 q (w509575 l) := by
  simp only [v388146, v558972, show w509575 l = 2 * l from rfl, show w431635 l = 2 * l + 1 from rfl]
  simp [show 2 * l + 1 < 2 * d by omega, show (2 * l + 1) % 2 = 1 by omega]; rfl

theorem w034662 (d : ℕ) (n : v642603) : (v388146 q d n).1 = n.1 := by
  unfold v388146
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d <;> simp [h]

theorem w330695 {d : ℕ} {n : v642603} (h : n ∉ both q (Finset.range d)) :
    v388146 q d n = n := by
  obtain ⟨a, b⟩ := n
  refine if_neg fun hab => h (w986675.2 ?_)
  obtain ⟨ha, hb⟩ : a = q - 2 ∧ b < 2 * d := hab
  subst ha
  refine ⟨b / 2, Finset.mem_range.2 (by omega), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one b with e | e
  exacts [.inl (Prod.ext rfl (show 2 * (b / 2) = b by omega)),
    .inr (Prod.ext rfl (show 2 * (b / 2) + 1 = b by omega))]

theorem w265889 (q d : ℕ) : Function.Involutive (v388146 q d) := by
  rintro ⟨a, b⟩
  by_cases h1 : a = q - 2
  · by_cases h2 : b < 2 * d
    · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have : b + 1 < 2 * d := by omega
        have : (b + 1) % 2 = 1 := by omega
        simp [v388146, h1, h2, hb, *]; rfl
      · have : b - 1 < 2 * d := by omega
        have : (b - 1) % 2 = 0 := by omega
        have : b - 1 + 1 = b := by omega
        simp [v388146, h1, h2, hb, *]; rfl
    · simp [v388146, h2]; rfl
  · simp [v388146, h1]; rfl

theorem w409774 (hq : 2 ≤ q) (d : ℕ) : ∃ τ : w328301,
    (∀ g : w666990 (ZMod q), w666990.w231743 g d → τ * w687699 q w509575 g = w687699 q w431635 g * τ) ∧ ∀ l < d,
      (w253013 {v558972 q (w509575 l)}).move τ.1 = w253013 {v558972 q (w431635 l)} ∧
        (v187697 {v558972 q (w509575 l)}).move τ.1 = v187697 {v558972 q (w431635 l)} := by
  let t : ℕ → Equiv.Perm ℕ := fun k =>
    Function.Involutive.toPerm (fun m => (v388146 q d (k, m)).2) fun m => by
    change (v388146 q d (k, (v388146 q d (k, m)).2)).2 = m
    rw [show ((k, (v388146 q d (k, m)).2) : v642603) = v388146 q d (k, m) from Prod.ext
        (w034662 (q := q) d (k, m)).symm rfl]
    exact congrArg Prod.snd (w265889 q d ((k, m) : v642603))
  have ht : w066047 t = v388146 q d := funext fun n => Prod.ext (w034662 (q := q) d n).symm rfl
  have inv : ∀ n, w066047 t (w066047 t n) = n := fun n => by rw [ht]; exact w265889 q d n
  have hτ : Renaming (w266480 t) (both q (Finset.range d)) :=
    w063112.w192030 inv fun n hn => ht ▸ w330695 hn
  let τ : w328301 := ⟨w266480 t, _, hτ⟩
  have hc : ∀ m, w205776 τ (v724479 q m) = v724479 q (v388146 q d (v558972 q m)).2 := fun m => rfl
  have w879939 : ∀ l < d, w205776 τ (v724479 q (w509575 l)) = v724479 q (w431635 l) := fun l hl => by
    rw [hc, w692542 hl]; rfl
  have w752463 : ∀ l < d, w205776 τ (v724479 q (w431635 l)) = v724479 q (w509575 l) := fun l hl => by
    rw [hc, w877981 hl]; rfl
  refine ⟨τ, fun g hg => ?_, fun l hl => ⟨?_, ?_⟩⟩
  · have hE := w480470 w509575 hq hg
    have hO := w480470 w431635 hq hg
    have sub := w763435 (q := q) d
    refine w652189 hq (Renaming.mul hτ (hE.mono sub.1)) (Renaming.mul (hO.mono sub.2) hτ)
      fun n hn => ?_
    obtain ⟨l, hl, rfl | rfl⟩ := w986675.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [w514767] <;>
      have hl' := Finset.mem_range.1 hl
    · rw [w879939 l hl', w286819 hq, w286819 hq,
        w664536 fun m hm => w879939 m (Finset.mem_range.1 (hg.2 l hl' hm))]
      rfl
    · rw [w752463 l hl', w346387 hE (w141987 d l), w752463 l hl',
        w346387 hO (w711804 d l)]
  · ext a b
    simp only [w359708.w863001, w359708.w947243, Finset.mem_singleton, forall_eq]
    have key : ∀ {x y : v642603}, x = y → (a x = b x ↔ a y = b y) := by rintro x y rfl; rfl
    exact key (show w066047 t (v558972 q (w509575 l)) = v558972 q (w431635 l) by rw [ht, w692542 hl])
  · ext a b
    simp only [w359708.w863001, w359708.w741378, Finset.mem_singleton]
    have e : ∀ n, w066047 t n = v558972 q (w509575 l) ↔ n = v558972 q (w431635 l) := fun n =>
      ⟨fun h' => (inv n).symm.trans (by rw [show w066047 t n = _ from h', ht, w692542 hl]),
        fun h' => by rw [show n = _ from h', ht, w877981 hl]⟩
    constructor
    · intro H n hn
      have := H (w066047 t n) fun h' => hn ((e n).1 h')
      have key : ∀ {x y : v642603}, x = y → (a x = b x → a y = b y) := by
        rintro x y rfl; exact id
      exact key (inv n) this
    · intro H n hn
      exact H _ fun h' =>
        hn ((inv n).symm.trans (by rw [show w066047 t n = _ from h', ht, w877981 hl]))

end w357961.w534253.w357961.w080701.w188164

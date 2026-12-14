module

public import P.M36468

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma w550971 {J N T V : Type} (nm : J → Option N) (w384715 : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {w723876 : J → F} {tg : J → T} {w161593 : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → w723876 i = v777704 (w384715 i))
    (w111155 : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (w384715 i ↔ w384715 k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (w384715 k ↔ ¬ w384715 i))
    (w107972 : ∀ i n, nm i = some n → ¬ w384715 i → w161593 i = val n) :
    w394501 ac w723876 tg w161593 ↔ ∀ i n, nm i = some n → w384715 i → w161593 i = val n := by
  have w118672 : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [w111155 i n hi, w111155 k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, w934057, e, r, v, -⟩ := h i (act i n hi)
    have hj := w118672 i j n hi w934057 e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (w107972 j n hj fun w526082 => r (w279204 (iff_of_true li w526082)))
  · intro h i w465623
    have all : ∀ k n, nm k = some n → w161593 k = val n := fun k n hk => by
      by_cases w265582 : w384715 k
      exacts [h k n hk w265582, w107972 k n hk w265582]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 w465623)
    obtain ⟨j, hj, w526082⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [w111155 i n hi, w111155 j n hj], ?_, by rw [all i n hi, all j n hj], fun k w075445 e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : w384715 i <;> simp [w526082, li]
    · have hk := w118672 i k n hi w075445 e
      by_cases w265582 : w384715 k ↔ w384715 i
      · exact .inl (huniq k i n hk hi w265582)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma w351784 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    w043798 (fun _ => 1) ν v (ν j) = v j := by
  simp only [w043798, true_and, hν.eq_iff, w967944]

lemma w412838.w594954 (𝓛 : w412838) : 𝓛.v775217.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace w308973
variable {𝓛 : w412838} {p : w308973 𝓛}

lemma w899806 (hp : p.v364617) {n : 𝓛.w536022} {c : Fin (𝓛.H + 1)} :
    p.w049990 n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold w049990
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.w236689 × 𝓛.w812906, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma w249734 (hp : p.v364617) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : v188849 𝓛.T × 𝓛.w376745) (c : Fin (𝓛.H + 1)) :
    w733006 (p.v233583 o) = c ↔ p.w049990 (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [v233583, hd, Option.elim_some, w042790 (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure w048932 (p : w308973 𝓛) : Prop where
  inj : (𝓛.ψ p.v233583).Injective
  cell : ∀ o g q, 𝓛.ψ p.v233583 o = (g, .inl q) → p.w049990 (o.1, .inl o.2) = some q.1

lemma w687120 (hp : p.v364617) (hψ : 𝓛.w473265) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.w048932 := by
  obtain ⟨h1, h2⟩ := hψ p.v233583 (fun c => by simpa only [w249734 hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(w249734 hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (w249734 hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : v188849 𝓛.T} {n : 𝓛.w536022}

lemma w230439 {s : 𝓛.w464435 × 𝓛.w812906} : p.v672741 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma w858636 (hψ : p.w048932) {q : Fin 𝓛.π} : p.v672741 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.v233583 o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [v672741, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma w084184 (hψ : p.w048932) {r : Fin 𝓛.w392597} : p.v672741 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.v233583 o = (g, .inr r) ∧ p.w049990 (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [v672741, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma w503143 {u : Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685} : p.v672741 c g (.inr (.inr (.inr u))) = some n ↔
    p.w049990 (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [v672741, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def w545243 (p : w308973 𝓛) (n : 𝓛.w536022) : v188849 𝓛.T × 𝓛.w779882 :=
  n.2.elim (fun q => ((𝓛.ψ p.v233583 (n.1, q)).1, .inr ((𝓛.ψ p.v233583 (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma w238620 : ¬ (p.w545243 n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [w545243]

lemma w651776 (hψ : p.w048932) {i : v188849 𝓛.T × 𝓛.w779882} (hi : ¬ i.2.isLeft) :
    p.v672741 c i.1 i.2 = some n ↔ i = p.w545243 n ∧ p.w049990 n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (w858636 hψ).1 h
      exact ⟨by simp [w545243, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (w084184 hψ).1 h
      exact ⟨by simp [w545243, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := w503143.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.v233583 (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [w545243, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (w858636 hψ).2 ⟨_, ho, rfl⟩
      · exact (w084184 hψ).2 ⟨_, ho, hc, rfl⟩
    · exact w503143.2 ⟨hc, rfl⟩

lemma w916104 (hp : p.v364617) (hψ : p.w048932) (i k : v188849 𝓛.T × 𝓛.w779882) (hi : p.v672741 c i.1 i.2 = some n)
    (hk : p.v672741 c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((w651776 hψ li).1 hi).1.trans ((w651776 hψ (mt e.2 li)).1 hk).1.symm

lemma w465088 (hp : p.v364617) (hψ : p.w048932) (i : v188849 𝓛.T × 𝓛.w779882) (hi : p.v672741 c i.1 i.2 = some n) :
    ∃ k : v188849 𝓛.T × 𝓛.w779882, p.v672741 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.w545243 n, (w651776 hψ w238620).2 ⟨rfl, (w899806 hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false w238620 (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (w899806 hp).1 ((w651776 hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end w308973

end
end w357961.v810778

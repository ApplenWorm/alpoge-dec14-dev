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
  have w942166 : ∀ i k n m, nm i = some n → nm k = some m → (tg i = tg k ↔ n = m) := fun i k n m hi hk => by
    rw [w111155 i n hi, w111155 k m hk, hcd.eq_iff]
  constructor
  · intro h i n hi hl
    obtain ⟨j, hj, ht, hr, w573381, -⟩ := h i ((hac i).2 (by simp [hi]))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac j).1 hj)
    obtain rfl := (w942166 i j n m hi hm).1 ht
    rw [w573381, w107972 j n hm]
    intro hlj
    exact hr (by rw [hro i n hi, hro j n hm, w147641 hl, w147641 hlj])
  · intro h i hi
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hi)
    have w573381 : ∀ k, nm k = some n → w161593 k = val n := fun k hk => by
      by_cases hl : w384715 k
      · exact h k n hk hl
      · exact w107972 k n hk hl
    obtain ⟨j, hj, hlj⟩ := hex i n hn
    refine ⟨j, (hac j).2 (by simp [hj]), (w942166 i j n n hn hj).2 rfl, ?_, by rw [w573381 i hn, w573381 j hj], ?_⟩
    · rw [hro i n hn, hro j n hj]
      by_cases hl : w384715 i
      · rw [w147641 hl, w689352 (fun h' => hlj.1 h' hl)]; exact one_ne_zero
      · rw [w689352 hl, w147641 (hlj.2 hl)]; exact zero_ne_one
    · intro k hk ht
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
      obtain rfl := (w942166 i k n m hn hm).1 ht
      by_cases e : w384715 k ↔ w384715 i
      · exact .inl (huniq k i n hm hn e)
      · exact .inr (huniq k j n hm hj (by tauto))

lemma w351784 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    w043798 (fun _ => 1) ν v (ν j) = v j := by
  simp [w043798, hν.eq_iff, w967944]

lemma w412838.w594954 (𝓛 : w412838) : 𝓛.v775217.Injective := by
  intro n m h
  have h1 : n.1 = m.1 := funext fun t => congrFun h (.inl t)
  have h2 : 𝓛.cn n.2 = 𝓛.cn m.2 := funext fun t => congrFun h (.inr t)
  exact Prod.ext h1 (𝓛.cn.injective h2)

namespace w308973
variable {𝓛 : w412838} {p : w308973 𝓛}

lemma w899806 (hp : p.v364617) {n : 𝓛.w536022} {c : Fin (𝓛.H + 1)} :
    p.w049990 n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold w049990
  constructor
  · split_ifs with h
    · intro e
      obtain rfl := Option.some_inj.1 e
      exact ⟨_, _, _, h.choose_spec⟩
    · simp
  · rintro ⟨g, k, s, hs⟩
    have h : ∃ s : 𝓛.w236689 × 𝓛.w812906, p.src s.1 s.2 = some n := ⟨((g, c, k), s), hs⟩
    simp only [h, ↓reduceDIte, (hp.1 n _ _ _ _ h.choose_spec hs).1]

lemma w249734 (hp : p.v364617) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : v188849 𝓛.T × 𝓛.w376745) (c : Fin (𝓛.H + 1)) :
    w733006 (p.v233583 o) = c ↔ p.w049990 (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  simp only [v233583, hd, Option.elim]
  rw [w042790 (lt_of_lt_of_le d.2 hb), Fin.val_inj, Option.some_inj]

structure w048932 (p : w308973 𝓛) : Prop where
  inj : (𝓛.ψ p.v233583).Injective
  cell : ∀ o g q, 𝓛.ψ p.v233583 o = (g, .inl q) → p.w049990 (o.1, .inl o.2) = some q.1

lemma w687120 (hp : p.v364617) (hψ : 𝓛.w473265) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.w048932 := by
  have h := hψ p.v233583 (fun γ => by
      convert hp.2.2.2.2 γ using 2
      ext o
      simp [w249734 hp hb])
    fun o => by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
      rw [(w249734 hp hb o d).2 hd]
      exact d.2
  exact ⟨h.1, fun o g q hq => (w249734 hp hb o q.1).1 (h.2 o g q hq)⟩

variable {c : Fin (𝓛.H + 1)} {g : v188849 𝓛.T} {n : 𝓛.w536022}

lemma w230439 {s : 𝓛.w464435 × 𝓛.w812906} : p.v672741 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma w858636 (hψ : p.w048932) {q : Fin 𝓛.π} : p.v672741 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.v233583 o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [v672741, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      rw [hψ.inj (h.choose_spec.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, -⟩
    exact h ⟨o, ho⟩

lemma w084184 (hψ : p.w048932) {r : Fin 𝓛.w392597} : p.v672741 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.v233583 o = (g, .inr r) ∧ p.w049990 (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [v672741, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · rintro ⟨o, ho, -, rfl⟩
      rw [hψ.inj (h.choose_spec.1.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, hc, -⟩
    exact h ⟨o, ho, hc⟩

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
  · obtain ⟨g, _ | q | r | u⟩ := i
    · simp at hi
    · rw [w858636 hψ]
      rintro ⟨o, ho, rfl⟩
      exact ⟨by simp [w545243, ho], hψ.cell o g (c, q) ho⟩
    · rw [w084184 hψ]
      rintro ⟨o, ho, hc, rfl⟩
      exact ⟨by simp [w545243, ho], hc⟩
    · rw [w503143]
      rintro ⟨hc, rfl⟩
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, w | u⟩ := n
    · rcases hk : 𝓛.ψ p.v233583 (g, w) with ⟨g', ⟨d, q⟩ | r⟩
      · obtain rfl : d = c := Option.some_inj.1 ((hψ.cell _ _ _ hk).symm.trans hc)
        simp only [w545243, Sum.elim_inl, hk, Sum.map_inl]
        exact (w858636 hψ).2 ⟨(g, w), hk, rfl⟩
      · simp only [w545243, Sum.elim_inl, hk, Sum.map_inr]
        exact (w084184 hψ).2 ⟨(g, w), hk, hc, rfl⟩
    · exact w503143.2 ⟨hc, rfl⟩

lemma w916104 (hp : p.v364617) (hψ : p.w048932) (i k : v188849 𝓛.T × 𝓛.w779882) (hi : p.v672741 c i.1 i.2 = some n)
    (hk : p.v672741 c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · obtain ⟨g', s' | _⟩ := k
      · obtain ⟨h1, h2⟩ := hp.1 n _ _ _ _ hi hk
        have hg : g = g' := congrArg Prod.fst h1
        have hs : s = s' := Prod.ext (congrArg (fun x => x.2.2) h1) h2
        subst hg hs
        rfl
      · simp at e
    · simp at h
  · rw [((w651776 hψ h).1 hi).1, ((w651776 hψ ((not_congr e).1 h)).1 hk).1]

lemma w465088 (hp : p.v364617) (hψ : p.w048932) (i : v188849 𝓛.T × 𝓛.w779882) (hi : p.v672741 c i.1 i.2 = some n) :
    ∃ k : v188849 𝓛.T × 𝓛.w779882, p.v672741 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · have hc := (w899806 hp).2 ⟨g, s.1, s.2, hi⟩
      exact ⟨p.w545243 n, (w651776 hψ w238620).2 ⟨rfl, hc⟩, by simp [w238620]⟩
    · simp at h
  · obtain ⟨g, k, s, hs⟩ := (w899806 hp).1 ((w651776 hψ h).1 hi).2
    exact ⟨(g, .inl (k, s)), hs, by simp [h]⟩
end w308973

end
end w357961.v810778

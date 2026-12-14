module
public import P.M35826
public import P.M51463

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w668363

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.v307400

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

private theorem w045039 {Γ ι : Type} {T : w131897 → Γ} (f : ι → W.M.F) (hf : ∀ j, v050344 T (f j)) :
    ∀ l : List ι, v050344 T ((l.map f).foldr (· ⊞₂ ·) 0)
  | [] => (w140289 T).1.zero
  | a :: l => (w140289 T).1.box _ (hf a) _ (w045039 f hf l)

private theorem w986415 {Γ ι : Type} {T : w131897 → Γ} (hT : Loc T) (η : w250134 p W.M)
    (w243587 : ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η) (s : OnePoint (w702044 p)) (f : ι → W.M.F)
    (hf : ∀ j, v050344 T (f j)) (j₀ : ι) :
    ∀ l : List ι, j₀ ∈ l → w628217.v748064 s (f j₀) η ≤ w628217.v748064 s ((l.map f).foldr (· ⊞₂ ·) 0) η
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    by_cases ha : a = j₀
    · subst ha
      have hb := w628217.w935685 η s (f a) ((l.map f).foldr (· ⊞₂ ·) 0)
      have h0 := w243587 _ (v050344.w982659 (w045039 f hf l) hT)
      linarith
    · have hl : j₀ ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := w986415 hT η w243587 s f hf j₀ l hl
      rw [w903466.w661912]
      have hb := w628217.w935685 η s ((l.map f).foldr (· ⊞₂ ·) 0) (f a)
      have h0 := w243587 _ (v050344.w982659 (hf a) hT)
      linarith

private theorem w003540 {Γ ι : Type} [Fintype ι] {T : w131897 → Γ} (hT : Loc T) (η : w250134 p W.M)
    (w243587 : ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η) (s : OnePoint (w702044 p)) (f : ι → W.M.F)
    (hf : ∀ j, v050344 T (f j)) (j₀ : ι) {e : W.M.F} (he : w406324 e) :
    w628217.v748064 s (f j₀) η ≤ w628217.v748064 s (w381257 Finset.univ f ⊞₂ e) η := by
  have h1 : w628217.v748064 s (f j₀) η ≤ w628217.v748064 s (w381257 Finset.univ f) η :=
    w986415 hT η w243587 s f hf j₀ _ (Finset.mem_toList.2 (Finset.mem_univ _))
  have h2 := w628217.w935685 η s (w381257 Finset.univ f) e
  have h3 := w243587 e he
  linarith

private theorem w383578 (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F) (u : W.M.F)
    (s : OnePoint (ZMod p)) : ∑ w ∈ N, w530770 (z w) u ≤ w530770 (v812354 p N z s) u := by
  have h1 := w618355 N z u
  have h2 := w628217.w024730 (w628217.w220534 _ u) (w784561 N z) (v343061 (K := w702044 p) p s)
  rw [w628217.w714518, w336367] at h2
  rw [w903466.w044525 (v812354 p N z s) u]
  linarith

private theorem w779989 {ι : Type} [Fintype ι] [DecidableEq ι] {G : w131897 → ι → ZMod (p ^ n)} (h : w369767 G)
    (i : ι) : w369767 fun ω => G ω i :=
  h.comp (w904530 (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i) fun x => ⟨fun _ => x, rfl⟩)

private theorem w611111 {ι : Type} [Fintype ι] [DecidableEq ι] {G G' : w131897 → ι → ZMod (p ^ n)}
    (h : w369767 (v908891 G G')) (i : ι) : w369767 (v908891 (fun ω => G ω i) fun ω => G' ω i) :=
  h.comp (w904530 ((Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i).prodMap
    (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i)) fun x => ⟨(fun _ => x.1, fun _ => x.2), rfl⟩)

private theorem w161581 {Γ Δ Θ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} {T : w131897 → Θ} (h : w704569 Z Z')
    (h' : w704569 Z' T) : w704569 Z T :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

private theorem w649187 {Γ : Type} {T : w131897 → Γ} {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (hT : w704569 (v908891 E₁ E₂) T) (v : OnePoint (ZMod p)) :
    v050344 T (w372404 S n a c E₁ E₂ v) := by
  obtain ⟨hu, hf, -⟩ := w418397 (p := p) hE v
  have h1 : v050344 T (w255659 S n a (w339665 E₁ E₂ v)) :=
    (w883580.w264836.w413941 S ha (w063112.w812984 hu)).mono
      (w161581 (w161581 (w063112.w918754 _ _) hf) hT)
  have h2 : v050344 T (w255659 S n c (w734374 E₁ E₂ v)) :=
    (w883580.w264836.w413941 S hc (w063112.w949131 hu)).mono
      (w161581 (w161581 (w063112.w240671 _ _) hf) hT)
  exact (w140289 T).1.box _ h1 _ h2

open Classical in
private theorem w895884 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (w350689 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∀ η' : w250134 p W.M, (∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η') →
      w628217.v748064 (v343061 (K := w702044 p) p v) (w372404 S n (σ • a) (σ • c) E₁ E₂ v) η' ≤
        w628217.v748064 (v343061 (K := w702044 p) p v) (z v) η')
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∀ η' : w250134 p W.M, (∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η') →
      w628217.v748064 (v343061 (K := w702044 p) p (v₀ : OnePoint (ZMod p)))
          (w372404 S n (w398937 n fun _ => lo) 0 E₁ E₂ (v₀ : OnePoint (ZMod p))) η' ≤
        w628217.v748064 (v343061 (K := w702044 p) p (v₀ : OnePoint (ZMod p))) (z v₀) η')
    (s : OnePoint (ZMod p))
    (w136683 : 8 * √(n : ℝ) * w225675 (v812354 p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * w548253 p n a c - w579473 p n a c + lo * v296260 p n a - 2 ≤
      w530770 (v812354 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (w372404 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : w372404 S 0 a c E₁ E₂ s = 0 := by
      unfold w372404 w501155
      rw [w883580.Cone.w158941.w496677, w883580.Cone.w158941.w496677, w360789]
    rw [hl]
    simp [w548253, w579473, v376252, w883580.Cone.v296260]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨w957165, w173450⟩ : ∃ w957165 : OnePoint (ZMod p) → Fin 3,
        ∀ v, w957165 v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 := ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∀ η' : w250134 p W.M,
        (∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η') →
        w628217.v748064 (v343061 (K := w702044 p) p v) (w372404 S n (w920300.v307400.w498265.w416474 n σ lo hi a (w957165 v))
          (w920300.v307400.w498265.w986697 σ c (w957165 v)) E₁ E₂ v) η' ≤ w628217.v748064 (v343061 (K := w702044 p) p v) (z v) η' := by
      intro v w573381
      rcases Finset.mem_insert.1 w573381 with rfl | w974297
      · rw [w173450, if_pos rfl]
        exact hz₀
      · have w713276 : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ w974297)
        rw [w173450, if_neg w713276]
        exact hz v w974297
    have h := w920300.w392379.w698525 S hW ha hc hac w350689 hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) w957165 hp' z hz' s w136683
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, w920300.v307400.w498265.w028165 p n σ lo hi a c (w957165 v) =
        ∑ _v ∈ N, w920300.v307400.w498265.w028165 p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v w974297 => by
        rw [w173450, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ w974297))]
    have h0 : w920300.v307400.w498265.w028165 p n σ lo hi a c 0 = σ * w548253 p n a c := rfl
    have h1 : w920300.v307400.w498265.w028165 p n σ lo hi a c (w957165 (v₀ : OnePoint (ZMod p))) =
        lo * v296260 p n a := by
      rw [w173450, if_pos rfl]
      rfl
    have h2 : ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((a m μ : ℝ) - c m μ) * μ ∂w099946 p = w579473 p n a c := rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1, h2] at h
    linarith

open Classical in
theorem w763209 (hW : w356041) {Pl w776805 : Type} [Fintype Pl] [Fintype w776805]
    {a c : Pl → ℕ → ℝ → ℝ≥0} {d : w776805 → ℕ → ℝ → ℝ≥0}
    (ha : ∀ π, w849085 n (a π)) (hc : ∀ π, w849085 n (c π)) (hd : ∀ i, w849085 n (d i))
    (hac : ∀ π m, ∀ μ ∈ v383305 p, c π m μ ≤ a π m μ ∧ a π (m + 1) μ ≤ c π m μ)
    (w350689 : ∀ π m μ, a π m μ ≤ 1) (w110546 : ∀ i m μ, d i m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ π m μ, a π m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (w784730 : ∀ i m μ, d i m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (E₁ E₂ : Pl → w131897 → ZMod (p ^ n)) (F : w776805 → w131897 → ZMod (p ^ n))
    (hE : w369767 fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
    (N : Finset (OnePoint (ZMod p))) (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, w406324 e ∧
      z v = w381257 Finset.univ (Sum.elim (fun π => w372404 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => w255659 S n (σ • d i) (F i))) ⊞₂ e)
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, w406324 e ∧
      z v₀ = w381257 Finset.univ (fun π => w372404 S n (w398937 n fun _ => lo) 0 (E₁ π) (E₂ π) v₀) ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (w136683 : 8 * √(n : ℝ) * w225675 (v812354 p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * (∑ π, w548253 p n (a π) (c π) + ∑ i, v376252 p n (d i) (d i)) - ∑ π, w579473 p n (a π) (c π) +
        lo * ∑ π, v296260 p n (a π) - 2 * Fintype.card Pl ≤
      w530770 (v812354 p (insert (v₀ : OnePoint (ZMod p)) N) z s)
        (w381257 Finset.univ (Sum.elim (fun π => w372404 S n (a π) (c π) (E₁ π) (E₂ π) s)
          (fun i => w255659 S n (d i) (F i)))) := by
  classical
  have hT : Loc fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)) := hE.1
  obtain ⟨w767853, w704487, w418712⟩ := (w250976 (E := fun o π => E₁ π o)
    (E' := v908891 (fun o π => E₂ π o) fun o i => F i o)).1 hE
  have w109544 : w369767 fun o π => E₂ π o := w063112.w812984 w704487
  have w899486 : w369767 fun o i => F i o := w063112.w949131 w704487
  have hAB : w369767 (v908891 (fun o π => E₁ π o) fun o π => E₂ π o) :=
    w250976.2 ⟨w767853, w109544, w418712.mono (w063112.w656511 _) (w063112.w918754 _ _)⟩
  have w383021 : ∀ π, w369767 (v908891 (E₁ π) (E₂ π)) := fun π => w611111 hAB π
  have w851666 : ∀ i, w369767 (F i) := fun i => w779989 w899486 i
  have w702135 : ∀ π, w704569 (v908891 (E₁ π) (E₂ π))
      (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro π ω ω' h
    simp only [Prod.mk.injEq] at h
    show (E₁ π ω, E₂ π ω) = (E₁ π ω', E₂ π ω')
    rw [show E₁ π ω = E₁ π ω' from congrFun h.1 π, show E₂ π ω = E₂ π ω' from congrFun h.2.1 π]
  have w169600 : ∀ i, w704569 (F i) (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro i ω ω' h
    simp only [Prod.mk.injEq] at h
    exact congrFun h.2.2 i
  have w333658 : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hbl : w849085 n (w398937 n fun _ => lo) := w307353.w526436.w253548 n lo
  have w495285 : ∀ (v : OnePoint (ZMod p)) j, v050344 (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => w372404 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => w255659 S n (σ • d i) (F i)) j) := by
    intro v j
    rcases j with π | i
    · exact w649187 S (w883580.w264836.w703127 σ (ha π)) (w883580.w264836.w703127 σ (hc π)) (w383021 π)
        (w702135 π) v
    · exact (w883580.w264836.w413941 S (w883580.w264836.w703127 σ (hd i)) (w851666 i)).mono (w169600 i)
  have w649682 : ∀ π, v050344 (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (w372404 S n (w398937 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
    fun π => w649187 S hbl w333658 (w383021 π) (w702135 π) _
  have w284285 : ∀ π, (N.card : ℝ) * σ * w548253 p n (a π) (c π) - w579473 p n (a π) (c π) +
      lo * v296260 p n (a π) - 2 ≤
      w530770 (v812354 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (w372404 S n (a π) (c π) (E₁ π) (E₂ π) s) := by
    intro π
    refine w895884 S hW (ha π) (hc π) (hac π) (w350689 π) hlo hlh hhi (hsupp π) (w383021 π) N
      hσ hp z ?_ v₀ hv₀ ?_ s w136683
    · intro v w573381 η' w618899
      obtain ⟨e, he, w629826⟩ := hz v w573381
      rw [w629826]
      exact w003540 hT η' w618899 _ _ (w495285 v) (Sum.inl π) he
    · intro η' w618899
      obtain ⟨e, he, w629826⟩ := hz₀
      rw [w629826]
      exact w003540 hT η' w618899 _ _ w649682 π he
  have idle : ∀ i, (N.card : ℝ) * σ * v376252 p n (d i) (d i) ≤
      w530770 (v812354 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (w255659 S n (d i) (F i)) := by
    intro i
    have hu : w406324 (w255659 S n (d i) (F i)) :=
      v050344.w982659 (w883580.w264836.w413941 S (hd i) (w851666 i)) (w851666 i).1
    have hsum := w383578 (insert (v₀ : OnePoint (ZMod p)) N) z (w255659 S n (d i) (F i)) s
    rw [Finset.sum_insert hv₀] at hsum
    have hpos : ∀ {a' : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}, w849085 n a' → w369767 E →
        0 ≤ w530770 (w255659 S n (d i) (F i)) (w255659 S n a' E) := fun ha' w745764 => by
      rw [w903466.w044525]
      exact w086207 S ha' w745764 hu
    have w706694 : ∀ {a' c' : ℕ → ℝ → ℝ≥0}, w849085 n a' → w849085 n c' → ∀ v π,
        0 ≤ w530770 (w255659 S n (d i) (F i)) (w372404 S n a' c' (E₁ π) (E₂ π) v) := by
      intro a' c' ha' hc' v π
      obtain ⟨w723382, -, -⟩ := w418397 (p := p) (w383021 π) v
      have h1 := w903466.w828581 (w255659 S n (d i) (F i)) (w255659 S n a' (w339665 (E₁ π) (E₂ π) v))
        (w255659 S n c' (w734374 (E₁ π) (E₂ π) v))
      have h2 := hpos ha' (w063112.w812984 w723382)
      have h3 := hpos hc' (w063112.w949131 w723382)
      exact le_trans (by linarith) h1
    have w925635 : ∀ w ∈ N, (σ : ℝ) * v376252 p n (d i) (d i) ≤ w530770 (z w) (w255659 S n (d i) (F i)) := by
      intro w hw
      obtain ⟨e, he, w629826⟩ := hz w hw
      rw [w629826, w903466.w044525]
      have h1 := w903466.w828581 (w255659 S n (d i) (F i)) (w381257 Finset.univ
        (Sum.elim (fun π => w372404 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => w255659 S n (σ • d i) (F i)))) e
      have h2 := w357961.w080701.w667358 (w255659 S n (d i) (F i)) Finset.univ
        (Sum.elim (fun π => w372404 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => w255659 S n (σ • d i) (F i)))
      rw [Fintype.sum_sum_type] at h2
      simp only [Sum.elim_inl, Sum.elim_inr] at h2
      have h3 : 0 ≤ w530770 (w255659 S n (d i) (F i)) e := w086207 S (hd i) (w851666 i) he
      have h4 : 0 ≤ ∑ π, w530770 (w255659 S n (d i) (F i)) (w372404 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w) :=
        Finset.sum_nonneg fun π _ =>
          w706694 (w883580.w264836.w703127 σ (ha π)) (w883580.w264836.w703127 σ (hc π)) w π
      have h5 : w530770 (w255659 S n (d i) (F i)) (w255659 S n (σ • d i) (F i)) ≤
          ∑ i', w530770 (w255659 S n (d i) (F i)) (w255659 S n (σ • d i') (F i')) :=
        Finset.single_le_sum (f := fun i' => w530770 (w255659 S n (d i) (F i)) (w255659 S n (σ • d i') (F i')))
          (fun i' _ => hpos (w883580.w264836.w703127 σ (hd i')) (w851666 i')) (Finset.mem_univ i)
      have w911673 : w530770 (w255659 S n (d i) (F i)) (w255659 S n (σ • d i) (F i)) = σ * v376252 p n (d i) (d i) := by
        rw [w524991 S (hd i) σ (w851666 i), w903466.w659468, w789026 S (hd i) (hd i) (w851666 i)]
      linarith
    have w855606 : 0 ≤ w530770 (z v₀) (w255659 S n (d i) (F i)) := by
      obtain ⟨e, he, w629826⟩ := hz₀
      rw [w629826, w903466.w044525]
      have h1 := w903466.w828581 (w255659 S n (d i) (F i)) (w381257 Finset.univ
        (fun π => w372404 S n (w398937 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))) e
      have h2 := w357961.w080701.w667358 (w255659 S n (d i) (F i)) Finset.univ
        (fun π => w372404 S n (w398937 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))
      have h3 : 0 ≤ w530770 (w255659 S n (d i) (F i)) e := w086207 S (hd i) (w851666 i) he
      have h4 : 0 ≤ ∑ π, w530770 (w255659 S n (d i) (F i))
          (w372404 S n (w398937 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
        Finset.sum_nonneg fun π _ => w706694 hbl w333658 _ π
      linarith
    have hN := Finset.sum_le_sum w925635
    rw [Finset.sum_const, nsmul_eq_mul] at hN
    linarith
  have w137697 := w357961.w080701.w667358 (v812354 p (insert (v₀ : OnePoint (ZMod p)) N) z s) Finset.univ
    (Sum.elim (fun π => w372404 S n (a π) (c π) (E₁ π) (E₂ π) s) (fun i => w255659 S n (d i) (F i)))
  rw [Fintype.sum_sum_type] at w137697
  simp only [Sum.elim_inl, Sum.elim_inr] at w137697
  have hP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => w284285 π
  have hI := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => idle i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hP hI
  linarith

end w920300.v307400.w668363

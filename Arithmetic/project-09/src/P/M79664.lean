import P.M27574

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 V.w618655

namespace w124432

lemma w318755 (hC : w173926) {N : ℕ} (f : MvPolynomial (Fin N) ℤ) :
    ∃ U : v107705, ∀ η, ev N U η = aeval (fun i : Fin N => η i) f := by
  obtain ⟨r, hr, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val f)
  refine ⟨r, fun η => ?_⟩
  unfold ev
  rw [(hC r []).2.2.2.2.2.1 ℂ (v918387 (List.range N) η), hr, aeval_rename,
    show v918387 (List.range N) η ∘ Fin.val = fun i : Fin N => η i from funext fun i => by simp [w757863, i.2]]

lemma w198184 (N : ℕ) (η : ℕ → ℂ) : ev N [] η = 0 := by simp [ev, v107705.val]

lemma w328476 (N : ℕ) (η : ℕ → ℂ) : ev N [(false, [])] η = 1 := by simp [ev, v107705.val]

lemma sound (w742565 : w323431) (hB : w450958) (w415612 : w324644) {σ : List ℕ × w838412 → ℕ}
    (hσ : ∀ G : ℕ → ℕ, w751228 G → ∀ N T c η x s, (∀ i ∈ T, i < N) → w597018 T η →
      w838412.v225906 c N T η → w098372 N η x → σ (T, c) ≤ s →
        w371575 (G s + s) T x ∨ w135607 (fun d => d * G (s + d)) N x)
    {N : ℕ} {E : List v107705} {T : List ℕ} {Q : List v107705} {s : ℕ} (hT : ∀ i ∈ T, i < N) {w : w755983}
    (hw : w895908 σ ((((N, E), T, Q), s), w)) (G : ℕ → ℕ) (hG : w751228 G) (hnd : T.Nodup) (x : ℕ → ℂ)
    (hx : v922859 E x) (hr : v352400 N T Q x) : w371575 (G s + s) T x ∨ w135607 (fun d => d * G (s + d)) N x := by
  dsimp only [w895908] at hw
  obtain ⟨w247127, w187560, w850106, w392929, w705478⟩ := hw
  by_cases hz : ∃ L ∈ w.2.1, ∀ U ∈ L, ev N U x = 0
  · left
    have hD : w.2.2.val (v918387 T x) = 0 := by
      by_contra w713276
      exact w705478 x ⟨⟨hx, hr, hz⟩, w713276⟩
    exact w105432 w742565 hB (s := G s + s) w.2.2 (w187560.trans (Nat.le_add_left _ _)) w850106 hD
  · obtain ⟨η, w396451, w516342, w872672⟩ := w415612 N T Q x hnd hT hr
    have hc : ∃ c ∈ w.1, c.v225906 N T η := by
      by_contra hno
      refine w392929 η ⟨w516342, fun L hL => ?_, fun c hc w573381 => hno ⟨c, hc, w573381⟩⟩ w396451
      by_contra w264725
      exact hz ⟨L, hL, fun U hU => by_contra fun w713276 => w264725 ⟨U, hU, fun h0 => w713276 (w482329 w872672 U h0)⟩⟩
    obtain ⟨c, hc, w573381⟩ := hc
    exact hσ G hG N T c η x s hT w396451 w573381 w872672 (w247127 c hc)

lemma v452909 (hC : w173926) (hD : w717639) (hT : w032250) (w005232 : v462320) (hV : w839236)
    (w601425 : w646857) (w833363 : w657308) (σ : List ℕ × w838412 → ℕ) {N : ℕ} {E : List v107705} {T : List ℕ}
    {Q : List v107705} (hT' : ∀ i ∈ T, i < N) (w713276 : T ≠ []) (hgen : ∀ x, v922859 E x → w206673 (w742652 N x)) :
    ∃ w : w755983, ∀ s, (w.1.map fun c => σ (T, c)).sum + size w.2.2 ≤ s → w895908 σ ((((N, E), T, Q), s), w) := by
  classical
  obtain ⟨⟨Z, w512847⟩, hiso⟩ := w833363 N T Q hT'
  let good : (ℕ → ℂ) → Prop := fun ρ =>
    ∃ x, v922859 E x ∧ w597018 T x ∧ v352400 N T Q x ∧ w098372 N x ρ ∧ w098372 N ρ x
  obtain ⟨w909851, -, w333706⟩ := w347242 Z.toList (fun ζ ρ =>
      (∃ η, w597018 T η ∧ v352400 N T Q η ∧ w098372 N η ζ ∧ w098372 N ζ η) →
        w597018 T ρ ∧ v352400 N T Q ρ ∧ w098372 N ρ ζ ∧ w098372 N ζ ρ) fun ζ _ => by
    by_cases h : ∃ η, w597018 T η ∧ v352400 N T Q η ∧ w098372 N η ζ ∧ w098372 N ζ η
    · obtain ⟨η, hη⟩ := h
      exact ⟨η, fun _ => hη⟩
    · exact ⟨ζ, fun h' => absurd h' h⟩
  have w394419 : ∀ η, w597018 T η → v352400 N T Q η →
      ∃ ρ ∈ w909851, w597018 T ρ ∧ v352400 N T Q ρ ∧ w098372 N ρ η ∧ w098372 N η ρ := by
    intro η hg hr
    obtain ⟨ζ, hζ, h1, h2⟩ := w512847 η hg hr
    obtain ⟨ρ, hρ, hp⟩ := w333706 ζ (Finset.mem_toList.2 hζ)
    obtain ⟨hg', hr', h3, h4⟩ := hp ⟨η, hg, hr, h1, h2⟩
    exact ⟨ρ, hρ, hg', hr', w755503 h3 h2, w755503 h1 h4⟩
  obtain ⟨cs, -, hcs⟩ := w347242 w909851 (fun ρ (c : w838412) => good ρ →
      ∃ x, v922859 E x ∧ w597018 T x ∧ v352400 N T Q x ∧ w098372 N x ρ ∧ w098372 N ρ x ∧ c.v225906 N T x) fun ρ _ => by
    by_cases h : good ρ
    · obtain ⟨x, hx, hg, hr, h1, h2⟩ := h
      obtain ⟨c, hc⟩ := w601425 N T Q x w713276 hT' hg hr (hgen x hx)
      exact ⟨c, fun _ => ⟨x, hx, hg, hr, h1, h2, hc⟩⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  have hsep : ∀ ρ ρ', v352400 N T Q ρ → ¬ good ρ → good ρ' → ∃ U : v107705, ev N U ρ = 0 ∧ ¬ ev N U ρ' = 0 := by
    rintro ρ ρ' hr hb ⟨x', hx', hg', hr', h1, h2⟩
    have hnb : ¬ w098372 N ρ ρ' := by
      intro h
      obtain ⟨τ, hτ⟩ := hiso ρ x' hg' hr (w755503 h h2)
      exact hb ⟨x', hx', hg', hr', w316793 τ hτ, w755503 h h2⟩
    obtain ⟨f, w029106, hf1⟩ : ∃ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => ρ i) f = 0 ∧ ¬ aeval (fun i : Fin N => ρ' i) f = 0 := by
      by_contra hno
      exact hnb fun f hf => by_contra fun h1 => hno ⟨f, hf, h1⟩
    obtain ⟨U, hU⟩ := w318755 hC f
    exact ⟨U, (hU ρ).trans w029106, fun h => hf1 ((hU ρ').symm.trans h)⟩
  obtain ⟨w032288, w971042, w113367⟩ := w347242 w909851 (fun ρ (L : List v107705) =>
      ((v352400 N T Q ρ ∧ ¬ good ρ) → ∀ U ∈ L, ev N U ρ = 0) ∧
        ∀ ρ' ∈ w909851, good ρ' → ∃ U ∈ L, ¬ ev N U ρ' = 0) fun ρ _ => by
    by_cases h : v352400 N T Q ρ ∧ ¬ good ρ
    · obtain ⟨L, w831488, hL2⟩ := w347242 w909851 (fun ρ' (U : v107705) =>
          ev N U ρ = 0 ∧ (good ρ' → ¬ ev N U ρ' = 0)) fun ρ' _ => by
        by_cases h' : good ρ'
        · obtain ⟨U, w721042, w315701⟩ := hsep ρ ρ' h.1 h.2 h'
          exact ⟨U, w721042, fun _ => w315701⟩
        · exact ⟨[], w198184 N ρ, fun h'' => absurd h'' h'⟩
      refine ⟨L, fun _ U hU => ?_, fun ρ' w694965 hg => ?_⟩
      · obtain ⟨_, _, h1, _⟩ := w831488 U hU
        exact h1
      · obtain ⟨U, hU, _, h2⟩ := hL2 ρ' w694965
        exact ⟨U, hU, h2 hg⟩
    · refine ⟨[[(false, [])]], fun h' => absurd h' h, fun ρ' _ _ => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      rw [w328476]
      exact one_ne_zero
  obtain ⟨w351783, -, w754727⟩ := w154460 hD hT hV
  have hB' : ∀ x, w098644 N E T Q w032288 x ↔ v922859 (w351783 ((((N, E), T, Q), 0), ([], w032288, []))) x := fun x => w754727 ((((N, E), T, Q), 0), ([], w032288, [])) x
  obtain ⟨D, hD0, hDz⟩ := w005232 (w351783 ((((N, E), T, Q), 0), ([], w032288, []))) T fun x hx hg => by
    obtain ⟨hxE, hxr, L, hL, w917961⟩ := (hB' x).2 hx
    obtain ⟨ρ, hρ, _, _, h1, h2⟩ := w394419 x hg hxr
    obtain ⟨w873201, -, -, hL2⟩ := w971042 L hL
    obtain ⟨U, hU, w713276⟩ := hL2 ρ hρ ⟨x, hxE, hg, hxr, h2, h1⟩
    exact w713276 (w482329 h2 U (w917961 U hU))
  refine ⟨(cs, w032288, D), fun s hs => ?_⟩
  dsimp only at hs
  have hsum : (cs.map fun c => σ (T, c)).sum ≤ s := le_trans (Nat.le_add_right _ _) hs
  refine ⟨fun c hc => le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => σ (T, c)) hc)) hsum,
    le_trans (Nat.le_add_left _ _) hs, hD0, ?_, ?_⟩
  · rintro η ⟨hr, hU, hc⟩ hg
    obtain ⟨ρ, hρ, _, hρr, h1, _⟩ := w394419 η hg hr
    by_cases hgd : good ρ
    · obtain ⟨c, hc', hgx⟩ := hcs ρ hρ
      obtain ⟨x, -, -, hxr, hx1, -, w573381⟩ := hgx hgd
      obtain ⟨τ, hτ⟩ := hiso x η hg hxr (w755503 hx1 h1)
      exact hc c hc' (w747102 hD hV c hT' τ hτ w573381)
    · obtain ⟨L, hL, w831488, -⟩ := w113367 ρ hρ
      obtain ⟨U, hU', w713276⟩ := hU L hL
      exact w713276 (w482329 h1 U (w831488 ⟨hρr, hgd⟩ U hU'))
  · rintro x ⟨hx, w713276⟩
    exact w713276 (hDz x ((hB' x).1 hx))

end w124432

open w124432 in
theorem w192296 : w124432 := by
  intro hC hB w742565 hE hD hT w005232 w132949 hV w361248 w601425 w415612 w833363
  obtain ⟨σ, w617200, hσ⟩ := w361248
  refine ⟨fun z => ∃ w : w755983, w895908 σ (z, w), w103606 hC w742565 hD hT hE w132949 hV w617200, fun N E T Q hT' => ⟨?_, ?_⟩⟩
  · rintro s ⟨w, hw⟩ G hG hnd x hx hr
    exact sound w742565 hB w415612 hσ hT' hw G hG hnd x hx hr
  · intro w713276 hgen
    obtain ⟨w, hw⟩ := v452909 hC hD hT w005232 hV w601425 w833363 σ hT' w713276 hgen
    exact ⟨_, fun s hs => ⟨w, hw s hs⟩⟩

end w439130.w824234

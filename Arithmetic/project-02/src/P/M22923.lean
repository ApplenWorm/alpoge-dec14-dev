module
public import P.M00728
public import P.M35996
public import P.M76217

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w214750 w439130.V.w214750.v131027
open w439130.V.w564828.w772755 (v333374 v440608 w585074)
open Fintype (card)

private theorem w586498 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, w586498 hb hg, he⟩

private theorem w666759 {X : w289150} {g g' : ℕ} (h : X.v074912 g) (hg : g ≤ g') : X.v074912 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => w968506 (h.size.1 j) hg,
    fun l => w968506 (h.size.2.1 l) hg, fun i => w968506 (h.size.2.2 i) hg⟩

private theorem w552000 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w594278 {X : w289150} {g g' e e' : ℕ} {J : ℝ} (h : X.w131981 g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.w131981 g' e' J := by
  obtain ⟨hs, ht, w721173, hgen⟩ := h
  have w513829 : 0 ≤ J := (Nat.cast_nonneg e).trans w721173.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have w681963 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨w666759 hs hg, ⟨fun l => (ht.1 l).trans (mul_le_mul_of_nonneg_right hg' w513829),
    fun i => (ht.2 i).trans (mul_le_mul_of_nonneg_right hg' w513829)⟩,
    ⟨w681963.trans w721173.1, fun k => (mul_le_mul_of_nonneg_right w681963 (w552000 _)).trans (w721173.2 k)⟩,
    fun f hf => hgen f (w968506 hf he)⟩

private theorem w129896 {X : w289150} {g g' : ℕ} {Φ : Finset X.K} (h : X.w302273 g Φ) (hg : g ≤ g') :
    X.w302273 g' Φ :=
  ⟨⟨h.1.1.trans hg, fun x hx => w968506 (h.1.2 x hx) hg⟩, h.2.1, h.2.2⟩

private theorem w522612 {X : w289150} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.w026923 g v) (hg : g ≤ g') : X.w026923 g' v :=
  ⟨h.1, h.2.1, fun a i => w968506 (h.2.2 a i) hg⟩

private theorem w908186 {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

private theorem w480343 {X : w289150} {r g g' : ℕ} {v v' : Fin r → Derivation ℚ X.K X.K}
    (w477261 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v)) (h : X.w465757 g v')
    (hg : g ≤ g') : X.w465757 g' v := by
  obtain ⟨b, t, hb, ht, w240261, w225853⟩ := h
  refine ⟨b, t, hb, ht, fun k => w968506 (w240261 k) hg, fun a k => ?_⟩
  refine w908186 (s := Set.range v') ?_ ?_
  · rintro d ⟨c, rfl⟩
    exact w225853 c k
  · rw [w477261]
    exact Submodule.subset_span ⟨a, rfl⟩

private theorem w566907 {G : ℕ → ℕ} (hvol : w224376 G) {X : w289150} {E : Finset Nat.Primes}
    {Φ : Finset X.K} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {J : ℝ} (hr : X.w131981 g (G g) J)
    (hΦ : X.w302273 g Φ) (w573381 : X.w026923 g v) : r ≤ g := by
  classical
  obtain ⟨f, hf, w557112, -⟩ := ((hvol X E Φ g (Fin r) v J hr hΦ w573381).1 none).2.1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra w713276
    apply w557112
    unfold w693344
    exact Matrix.det_zero_of_column_eq w713276 (fun i => by simp [hab])
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ ≤ Φ.card := Finset.card_le_card_of_injOn f (fun a _ => (hf a).1) hinj.injOn
    _ ≤ g := hΦ.1.1

private theorem w903833 {G : ℕ → ℕ} (w727006 : v074912.v602443 G) {X : w289150} {r k p : ℕ} (hX : X.v074912 p)
    (i : Fin (r + 1) → Fin X.s) (w795580 : (r + 1) * k ≤ p) (b : Fin (r + 1) → Fin k) :
    w854558 (G p) X.y (v440608 (X.T ∘ i) b) := by
  classical
  let E : w198150 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (b j : ℕ)
  have hT : ∀ l, w854558 p E.y ((X.T ∘ i) l) := fun l => hX.size.2.2 (i l)
  refine (w727006.2.1 E p (Fin (r + 1))).1 (X.T ∘ i) _ hT ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (b j).isLt.le]
      _ = (r + 1) * k := by simp
      _ ≤ p := w795580
  · rw [MvPolynomial.support_monomial]
    simp [Nat.one_le_two_pow]
  · simp
  · simp [Nat.one_le_two_pow]
  · simp
  · simp only [map_one, one_mul, MvPolynomial.aeval_monomial, map_one]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, v440608]

private theorem w620798 {G : ℕ → ℕ} (w320760 : w708222) (w727006 : v074912.v602443 G) (w107972 : w189488 G)
    (w160254 : w405352 G) {X : w289150} {r k p q : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {i : Fin (r + 1) → Fin X.s}
    {J : ℝ} (w268925 : p ≤ G p) (w206616 : G p ≤ G (G p)) (hX : X.v074912 p) (w573381 : X.w026923 p v) (w795580 : (r + 1) * k ≤ p)
    (hcard : k ^ (r + 1) ≤ G p) (hq : G (G (G p)) ≤ q) (w343556 : G (G p) ≤ q) (w074307 : q ≤ G q) (w262821 : X.w131981 q (G q) J)
    (hind : w585074 v (v440608 (k := k) (X.T ∘ i))) (y : (Fin (r + 1) → Fin k) → ℚ) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), m < k ^ (r + 1) ∧
      ∑ b, y b * X.z.val (v333374 (v ∘ a) (v440608 (X.T ∘ i) b)) ≠ 0 := by
  classical
  obtain ⟨mm, a, hmm, w557112⟩ := w320760 X.K r (Fin (r + 1) → Fin k) v (v440608 (X.T ∘ i)) hind
  have w346044 : card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  set M : Matrix (Fin (r + 1) → Fin k) (Fin (r + 1) → Fin k) X.K :=
    Matrix.of fun b l => v333374 (v ∘ a b) (v440608 (X.T ∘ i) l) with w357003
  let E : w198150 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  have hentry : ∀ b l, w854558 (G (G p)) X.y (M b l) := by
    intro b l
    refine w160254 X (G p) (mm b) (v ∘ a b) _ (w666759 hX w268925) ((hmm b).le.trans (w346044 ▸ hcard)) ?_
      (w903833 w727006 hX i w795580 l)
    intro c
    exact ⟨w573381.1 (a b c), fun j => w968506 (w573381.2.2 _ _) w268925⟩
  have w732176 : w854558 (G (G (G p))) X.y M.det :=
    (w727006.2.1 E (G (G p)) (Fin (r + 1) → Fin k)).2 M (by rw [w346044]; exact hcard.trans w206616) hentry
  have w135205 : X.z.val M.det ≠ 0 :=
    (((w107972 X q J).2 w262821 M.det (w968506 w732176 hq)).1) w557112
  have hmem : ∀ b l, M b l ∈ X.z.A := fun b l =>
    w262821.2.2.2 _ (w968506 (hentry b l) (w343556.trans w074307))
  rw [w439130.v262029.w374723.w374404.w722807 X.z M hmem] at w135205
  have w713276 : (M.map X.z.val).mulVec y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero w135205
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp w713276
  refine ⟨mm b, a b, by rw [← w346044]; exact hmm b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w357003, Matrix.of_apply, Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem w849778 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    G g + (g + 1) * (3 + (g + 1) * g) ≤ G^[7] g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.w397981 g)) hi
  have h0 : g ≤ G^[2] g := hG.w016201 2 g
  have h1 : g + 1 ≤ G^[3] g := hG.v707039 h0 (hc 1 (by norm_num) 2 le_rfl)
  have h2 : (g + 1) * g ≤ G^[4] g := hG.v904578 h1 (hG.up h0 (by norm_num))
  have h3 : 3 + (g + 1) * g ≤ G^[5] g := hG.v707039 (hc 3 (by norm_num) 4 (by norm_num)) h2
  have h4 : (g + 1) * (3 + (g + 1) * g) ≤ G^[6] g := hG.v904578 (hG.up h1 (by norm_num)) h3
  have h5 : G g ≤ G^[6] g := hG.up (i := 1) le_rfl (by norm_num)
  exact hG.v707039 h5 h4

private theorem w587554 {G : ℕ → ℕ} (hG : w767388 G) {g g₂ w046085 N : ℕ} (hg₂ : g₂ ≤ G^[7] g) (w730413 : w046085 = G^[6] g₂)
    (hN : N = 2 ^ G^[2] g₂ * (G w046085 + 1) + 1) : G^[N + 1] w046085 ≤ w126701 G g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.w397981 g)) hi
  have a1 : G^[2] g₂ ≤ G^[9] g := hG.up (hG.w907279 2 hg₂) (by norm_num)
  have a2 : 2 ^ G^[2] g₂ ≤ G^[10] g := hG.w089393 a1
  have a3 : w046085 ≤ G^[13] g := w730413 ▸ hG.up (hG.w907279 6 hg₂) (by norm_num)
  have w560602 : G w046085 ≤ G^[14] g := hG.v073861 a3
  have w531508 : G w046085 + 1 ≤ G^[15] g := hG.v707039 w560602 (hc 1 (by norm_num) 14 (by norm_num))
  have w142267 : 2 ^ G^[2] g₂ * (G w046085 + 1) ≤ G^[16] g := hG.v904578 (hG.up a2 (by norm_num)) w531508
  have a7 : 2 ^ G^[2] g₂ * (G w046085 + 1) + 15 ≤ G^[17] g := hG.v707039 w142267 (hc 15 (by norm_num) 16 (by norm_num))
  have w853095 : N + 1 + 13 = 2 ^ G^[2] g₂ * (G w046085 + 1) + 15 := by rw [hN]
  have w955566 : N + 1 + 13 ≤ G^[99] g := hG.up (i := 17) (w853095.le.trans a7) (by norm_num)
  exact (hG.w907279 (N + 1) a3).trans (hG.w519721 w955566)

theorem w313585 : w727071 := by
  intro w320760 G G' hGG' w727006 w107972 w638987 w160254 comm indep small w021027 order X E Φ r g v J w262821 hΦ w573381 w968821
  classical
  have hG : w767388 G := hGG'.1
  have w723954 : ∀ b, w126701 G b ≤ G' b := fun b => by simpa using hGG'.2 b
  have hlift : Lift G G' := v383889.lift (i := 0) hGG'
  have hJ' : (G' g : ℝ) ≤ J := w262821.2.2.1.1
  have w950232 : G g ≤ G' g := hlift.le (x := G g) (i := 1) le_rfl (by norm_num)
  have w839725 : g + 2 ≤ G g := hG.w188650 g
  have w281186 : 0 < J := lt_of_lt_of_le (by exact_mod_cast (show 0 < G' g by omega)) hJ'
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = G g + (g + 1) * (3 + (g + 1) * g) := ⟨_, rfl⟩
  have w392146 : g₂ ≤ G^[7] g := hg₂ ▸ w849778 hG g
  have w681389 : G g ≤ g₂ := by rw [hg₂]; omega
  have w378092 : ∀ i ≤ 92, G^[i] g₂ ≤ G' g := fun i hi =>
    hlift.le (hG.w907279 i w392146) (by omega)
  obtain ⟨k, hkle, w532320, w740289⟩ := small g₂
  obtain ⟨w046085, w730413⟩ : ∃ w046085, w046085 = G^[6] g₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ G^[2] g₂ * (G w046085 + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = G^[N] w046085 := ⟨_, rfl⟩
  have w415612 : G e ≤ G' g := by
    rw [he, ← Function.iterate_succ_apply' G N w046085]
    exact (w587554 hG w392146 w730413 hN).trans (w723954 g)
  have w485840 : ∀ j ≤ N, G^[j] w046085 ≤ e := fun j hj => he ▸ hG.w324033 hj le_rfl
  have heG : e ≤ G e := (hG.v269580 e).le
  have w558832 : ∀ j, g₂ ≤ G^[j] w046085 := fun j =>
    (w730413 ▸ hG.w016201 6 g₂ : g₂ ≤ w046085).trans (hG.w016201 j w046085)
  have w587894 : ∀ j, G g ≤ G^[j] w046085 := fun j => w681389.trans (w558832 j)
  have w995718 : ∀ j, g ≤ G^[j] w046085 := fun j => (by omega : g ≤ G g).trans (w587894 j)
  have w112245 : g ≤ e := he ▸ w995718 N
  have w848679 : G g ≤ e := he ▸ w587894 N
  have w840286 : r ≤ g := w566907 w638987 (E := E) (w594278 w262821 le_rfl w950232) hΦ w573381.1
  obtain ⟨v', w921805, w477261, hcomm, w208364⟩ := comm X r g e v J w112245 (w594278 w262821 le_rfl w415612) w573381
  have w158404 : ∀ Φ', X.w302273 e Φ' → Φ ⊆ Φ' → X.w794445 E Φ' v' (-(J / (g + 1))) :=
    fun Φ' h₁ h₂ => w208364 E Φ' _ h₁ (w968821 Φ' (w129896 h₁ (heG.trans w415612)) h₂)
  have w826957 : g₂ ≤ G g₂ := (hG.v269580 g₂).le
  rcases indep X r (G g₂) k v' (w666759 w262821.1 ((by omega : g ≤ g₂).trans w826957))
      (w522612 w921805 (w681389.trans w826957)) hkle with hint | ⟨i, hind⟩
  · exact w480343 w477261 hint (w378092 2 (by norm_num))
  exfalso
  obtain ⟨y, hy0, w047734, w307406⟩ := w740289 X r v' i J
    (w594278 w262821 (by omega) (w378092 1 (by norm_num))) (w522612 w921805 w681389) hcomm
  have w578897 : k ≤ G^[1] g₂ := hkle
  have hr1 : r + 1 ≤ G^[1] g₂ := (by omega : r + 1 ≤ g₂).trans w826957
  have w795580 : (r + 1) * k ≤ G^[2] g₂ := hG.v904578 hr1 w578897
  have w462571 : k ^ (r + 1) ≤ G^[2] g₂ := hG.v049081 w578897 hr1
  have h2g : g ≤ G^[2] g₂ := (by omega : g ≤ g₂).trans (hG.w016201 2 g₂)
  have w485891 : g ≤ G^[5] g₂ := (by omega : g ≤ g₂).trans (hG.w016201 5 g₂)
  obtain ⟨m₀, a₀, hm₀, w713276⟩ := w620798 w320760 w727006 w107972 w160254 (p := G^[2] g₂) (q := G^[5] g₂)
    (hG.v269580 _).le (hG.1 (hG.v269580 _).le) (w666759 w262821.1 h2g)
    (w522612 w921805 (w681389.trans (hG.w016201 2 g₂))) w795580 (w462571.trans (hG.v269580 _).le) le_rfl
    (hG.w324033 (i := 4) (j := 5) (by norm_num) le_rfl) (hG.v269580 _).le
    (w594278 w262821 w485891 (w378092 6 (by norm_num))) hind y hy0
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (v333374 (v' ∘ a) (v440608 (X.T ∘ i) b)) ≠ 0 :=
    ⟨m₀, a₀, w713276⟩
  have w172518 : Nat.find hex ≤ m₀ := Nat.find_min' hex ⟨a₀, w713276⟩
  have w894951 : g₂ * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (w307406 _ (not_le.mp h) a)
  have w109706 : Nat.find hex ≤ G^[2] g₂ := by omega
  have w381833 : r + 1 + k + Nat.find hex ≤ w046085 := by
    have h₁ : r + 1 + k ≤ G^[2] g₂ := hG.v707039 hr1 w578897
    have h₂ : r + 1 + k + Nat.find hex ≤ G^[3] g₂ := hG.v707039 h₁ w109706
    exact h₂.trans (w730413 ▸ hG.w324033 (by norm_num) le_rfl)
  have w424931 : ∀ j ≤ N, ∃ Ψ : Finset X.K, X.w302273 (G^[j] w046085) Ψ ∧ Φ ⊆ Ψ ∧
      X.w907786 E Φ v' + j * (J / 2 ^ Nat.find hex) ≤ X.w907786 E Ψ v' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Φ, w129896 hΦ (w995718 0), subset_rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨Ψ, hΨ, hsub, w060341⟩ := ih (by omega)
      have w793747 : G (G^[j] w046085) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G j w046085]
        exact (w485840 (j + 1) hj).trans (heG.trans w415612)
      obtain ⟨w306442, w795795, w117265, w169087⟩ := order X E Ψ r (r + 1) k (Nat.find hex) (G^[j] w046085) v' i y
        (J / (g + 1)) g J (w594278 w262821 (w995718 j) w793747) hΨ (w522612 w921805 (w587894 j))
        (w381833.trans (hG.w016201 j w046085)) (fun l => w262821.2.1.2 l)
        (w158404 Ψ (w129896 hΨ (w485840 j (by omega))) hsub) w047734
        (fun l hl a => by
          by_contra h
          exact Nat.find_min hex hl ⟨a, h⟩) (Nat.find_spec hex)
      refine ⟨w306442, by rw [Function.iterate_succ_apply']; exact w795795, hsub.trans w117265, ?_⟩
      set m := Nat.find hex
      have w459039 : (g₂ : ℝ) * k ≤ m := by exact_mod_cast w894951
      have w367924 : ((g : ℝ) + 1) * (3 + (g + 1) * g) ≤ g₂ := by rw [hg₂]; push_cast; linarith
      have w931733 : (r : ℝ) ≤ g := by exact_mod_cast w840286
      have w421781 : (1 : ℝ) ≤ k := by exact_mod_cast w532320
      have w255218 : (G (G^[j] w046085) : ℝ) ≤ J := (by exact_mod_cast w793747 : (G (G^[j] w046085) : ℝ) ≤ G' g).trans hJ'
      have hg1 : (0 : ℝ) < g + 1 := by positivity
      have hA : (3 + (g + 1) * g) * k * J ≤ m * (J / (g + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hg1]
        have h₁ := mul_le_mul_of_nonneg_right w367924 (by positivity : (0 : ℝ) ≤ k * J)
        have h₂ := mul_le_mul_of_nonneg_right w459039 w281186.le
        linarith
      have hB : (k : ℝ) * (1 + ((r + 1 : ℕ) : ℝ) * g) * J ≤ k * (1 + (g + 1) * g) * J := by
        push_cast
        have : ((r : ℝ) + 1) * g ≤ (g + 1) * g := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have w492424 : (0 : ℝ) ≤ k * J := by positivity
        have h₃ := mul_le_mul_of_nonneg_left this w492424
        linarith
      have w492424 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left w281186.le w421781
      have hΔ : J ≤ 2 ^ m * (X.w907786 E w306442 v' - X.w907786 E Ψ v') := by linarith
      have w870431 : J / 2 ^ m ≤ X.w907786 E w306442 v' - X.w907786 E Ψ v' := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      push_cast
      linarith
  obtain ⟨Ψ, hΨ, hsub, w060341⟩ := w424931 N le_rfl
  have w185948 : X.w302273 e Ψ := he ▸ hΨ
  have w974735 := w021027 X E Ψ r e v' (-(J / (g + 1))) J (w594278 w262821 w112245 w415612) w185948
    (w522612 w921805 w848679) (w158404 Ψ w185948 hsub)
  have w798242 : G w046085 ≤ G' g := w730413 ▸ w378092 7 (by norm_num)
  have w800715 := (w638987 X E Φ w046085 (Fin r) v' J (w594278 w262821 (w995718 0) w798242) (w129896 hΦ (w995718 0))
    (w522612 w921805 (w587894 0))).2.2.1
  set m := Nat.find hex
  have w793207 : (G r : ℝ) ≤ J := (by exact_mod_cast (hG.1 w840286).trans w950232 : (G r : ℝ) ≤ G' g).trans hJ'
  have w730986 : (r : ℝ) * -(J / (g + 1)) ≤ 0 := by
    have : 0 ≤ J / (g + 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (neg_nonpos.mpr this)
  have w130709 := (abs_le.mp w800715).1
  have ht : 0 < J / 2 ^ m := by positivity
  have w271595 : (2 : ℝ) ^ m * (J / 2 ^ m) = J := by field_simp
  have w527694 : (2 : ℝ) ^ m ≤ 2 ^ G^[2] g₂ := pow_le_pow_right₀ (by norm_num) w109706
  have hN' : (2 : ℝ) ^ m * (G w046085 + 1) + 1 ≤ N := by
    rw [hN]
    push_cast
    have : (0 : ℝ) ≤ G w046085 + 1 := by positivity
    gcongr
  have h₁ := mul_le_mul_of_nonneg_right hN' ht.le
  have h₂ : (2 : ℝ) ^ m * (G w046085 + 1) * (J / 2 ^ m) = (G w046085 + 1) * J := by
    calc (2 : ℝ) ^ m * (G w046085 + 1) * (J / 2 ^ m) = (G w046085 + 1) * ((2 : ℝ) ^ m * (J / 2 ^ m)) := by ring
      _ = (G w046085 + 1) * J := by rw [w271595]
  linarith

end w439130.V.w214750.w772755

module

public import P.M22798
public import P.M77916
public import P.M47491
public import P.M42796
public import P.M10057
public import P.M01645
public import P.M58996
public import P.M24116
public import P.M04517
public import P.M81169

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w466250
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

section Aux
open w357961.w560388

theorem w375732 {K : Type} [Field K] {W : w058570 K} {σ : Type} (s : Finset σ) :
    w381257 s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold w381257
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, w903466.w360789]

theorem w798968 {T κ Δ : Type} [Fintype T] [DecidableEq T] {m : ℕ} [NeZero m] {Z : w131897 → Δ}
    (E' : Unit × T → w131897 → ZMod m) (w745764 : w369767 (fun o i => E' i o)) (hi : Indep (fun o i => E' i o) Z)
    (g : κ × T → Δ → ZMod m) (i : κ × T) :
    w369767 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z := by
  have hc : w369767 (E' ((), i.2)) := ((w834876 (E := E')).1 w745764).1 ((), i.2)
  have w230147 : Indep (E' ((), i.2)) Z :=
    Indep.mono hi (fun ω ω' h => congrFun h ((), i.2)) (w357961.w080701.w063112.w656511 Z)
  exact Indep.w381272 hc w230147 fun d => Equiv.addRight (g i d)

theorem w832400 {n : ℕ} {κ : Type} [DecidableEq κ] (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, w849085 n (b k))
    (s : Finset κ) : w849085 n (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := hb k
    obtain ⟨g1, ⟨B, hB⟩, w731638, w969539⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (w731638 m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, w969539 m hm, add_zero]

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

theorem w993020 {Γ Δ : Type} {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} (h : Indep Z₁ Z₂) {x u : W.M.F}
    (hN : w521195 x) (hx : v050344 Z₁ x) (hu : v050344 Z₂ u) : w530770 u x = 0 := by
  have h1 := w368836.w627729 h hN hx hu hu
  have h2 := Top.w387179 u x
  rw [w903466.w661912 u x, w044525 u (x ⊞₂ u), h1, w206583] at h2
  linarith

theorem w284833 [NeZero (p ^ n)] {κ : Type} [DecidableEq κ] {ℒ : Set W.M.F} (w900957 : w062227 ℒ)
    {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (hmem : ∀ c, w849085 n c → w255659 S n c E ∈ ℒ)
    (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, w849085 n (b k)) (s : Finset κ) :
    w255659 S n (∑ k ∈ s, b k) E = w381257 s fun k => w255659 S n (b k) E := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, w883580.Cone.w549911 S hE]
    simp [w381257]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, w883580.Cone.w890105 S (hb k) (w832400 b hb s) hE, ih,
      w357961.w080701.w665105 w900957 hk fun i _ => hmem _ (hb i)]

theorem w271449 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, w849085 n (a i)) (w350689 : ∀ i j μ, a i j μ ≤ 1)
    (w118788 : ∀ k l τ, k ≠ l → w883580.Cone.v376252 p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} {Z : w131897 → Δ}
    (w512847 : Loc Z) (E' : Unit × T → w131897 → ZMod (p ^ n)) (w745764 : w369767 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (w513829 : w369767 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o)))
    (hip : w530770 (w381257 Finset.univ fun i => w255659 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (w851296 W Z) ≤ 0) :
    (w381257 Finset.univ fun i => w255659 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ⊞₂ w851296 W Z =
      (w381257 Finset.univ fun q : Unit × T => w255659 S n (∑ k, a (k, q.2)) (E' q)) ⊞₂ w851296 W Z := by
  classical
  set F : W.M.F := w851296 W Z with hF
  set y : W.M.F := w381257 Finset.univ fun i => w255659 S n (a i) fun o => E' ((), i.2) o + g i (Z o) with hy
  set R : W.M.F := w381257 Finset.univ fun q : Unit × T => w255659 S n (∑ k, a (k, q.2)) (E' q) with hR
  have hs : ∀ q : Unit × T, w849085 n (∑ k, a (k, q.2)) := fun q =>
    w832400 (fun k => a (k, q.2)) (fun k => ha _) _
  have w327966 : ∀ i, w369767 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z :=
    fun i => w798968 E' w745764 hi g i
  have w131366 : ∀ q, w369767 (E' q) := fun q => ((w834876 (E := E')).1 w745764).1 q
  obtain ⟨ℒ, w900957, hmem, hNF, -⟩ := S.w500293 (E := E') w745764
  have w475601 : ∀ q c, w849085 n c → w255659 S n c (E' q) ∈ ℒ := fun q c hc => hmem q _ (w883580.Cone.w616143 S hc)
  have w190356 : v050344 Z F := w866599 w512847
  have w804405 : w521195 F := w386961 w512847
  have w641680 : ∀ x ∈ ℒ, w530770 F x = 0 := fun x hx => w993020 hi (hNF x hx).1 (hNF x hx).2 w190356
  have w550395 : R ∈ ℒ := w900957.w734597.w381257 fun q _ => w475601 q _ (hs q)
  have hny : w225675 y ^ 2 = ∑ i, w883580.Cone.v376252 p n (a i) (a i) := by
    rw [← w206583]
    exact w883580.Cone.w241033 S ha ha w513829
  have hgs : ∀ q : Unit × T, w883580.Cone.v376252 p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) =
      ∑ k, w883580.Cone.v376252 p n (a (k, q.2)) (a (k, q.2)) := by
    intro q
    rw [← w883580.Cone.w789026 S (hs q) (hs q) (w131366 q),
      w284833 S w900957 (w131366 q) (w475601 q) (fun k => a (k, q.2)) (fun k => ha _) Finset.univ,
      w900957.w456797 (fun k _ => w475601 q _ (ha _)) (fun k _ => w475601 q _ (ha _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hlk => ?_) (by simp)]
    · exact w883580.Cone.w789026 S (ha _) (ha _) (w131366 q)
    · rw [w883580.Cone.w789026 S (ha _) (ha _) (w131366 q)]
      exact w118788 k l q.2 (Ne.symm hlk)
  have hnR : w225675 R ^ 2 = ∑ i, w883580.Cone.v376252 p n (a i) (a i) := by
    rw [← w206583, show w530770 R R = ∑ q : Unit × T, w883580.Cone.v376252 p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) from
      w883580.Cone.w241033 S hs hs w745764]
    simp only [hgs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Finset.sum_comm
  have w845738 : w530770 R F = 0 := by rw [w044525]; exact w641680 R w550395
  have w653367 : w530770 (R ⊞₂ F) F = w225675 F ^ 2 := by
    rw [w368836.w627729 hi (hNF R w550395).1 (hNF R w550395).2 w190356 w190356, w206583]
  have hci : ∀ i, w883580.Cone.v376252 p n (a i) (a i) ≤
      w530770 (w255659 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (R ⊞₂ F) := by
    rintro ⟨k, τ⟩
    have w190203 := w131366 ((), τ)
    have w576564 : Indep (E' ((), τ)) Z :=
      Indep.mono hi (fun ω ω' h => congrFun h ((), τ)) (w357961.w080701.w063112.w656511 Z)
    set c := w255659 S n (a (k, τ)) fun o => E' ((), τ) o + g (k, τ) (Z o) with hc
    set c' := w255659 S n (a (k, τ)) (E' ((), τ)) with hc'
    set r1 := w381257 (Finset.univ.erase k) fun l => w255659 S n (a (l, τ)) (E' ((), τ)) with hr1
    set r2 := w381257 (Finset.univ.erase ((), τ)) fun q : Unit × T => w255659 S n (∑ l, a (l, q.2)) (E' q) with w367731
    have w108071 : c' ∈ ℒ := w475601 _ _ (ha _)
    have w749955 : r1 ∈ ℒ := w900957.w734597.w381257 fun l _ => w475601 _ _ (ha _)
    have w754729 : r2 ∈ ℒ := w900957.w734597.w381257 fun q _ => w475601 q _ (hs q)
    have e1 : R = w255659 S n (∑ l, a (l, τ)) (E' ((), τ)) ⊞₂ r2 := by
      rw [hR, w367731]
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ((), τ))]
      rw [w357961.w080701.w665105 w900957 (by simp) fun q _ => w475601 q _ (hs q)]
    have e2 : w255659 S n (∑ l, a (l, τ)) (E' ((), τ)) = c' ⊞₂ r1 := by
      rw [w284833 S w900957 w190203 (w475601 _) (fun l => a (l, τ)) (fun l => ha _) Finset.univ, hr1, hc']
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
      rw [w357961.w080701.w665105 w900957 (by simp) fun l _ => w475601 _ _ (ha _)]
    have hr : r1 ⊞₂ r2 ∈ ℒ := w900957.box _ w749955 _ w754729
    have hsplit : R = c' ⊞₂ (r1 ⊞₂ r2) := by
      rw [e1, e2, w883580.Cone.w231364.w122333 w900957 w108071 w749955 w754729]
    set r := r1 ⊞₂ r2 with w350856
    have w800729 : c ⊞₂ F = c' ⊞₂ F := by
      have key := w548543 (w883580.Cone.w005909 S (ha (k, τ))).eqv
        (w883580.Cone.w230951 S (ha (k, τ)) (ϱ := 1) fun μ _ => w350689 _ 0 μ) w190203 w576564 (g (k, τ))
      rw [one_smul] at key
      exact key
    have hx : w530770 F (r ⊞₂ c') ≤ w530770 F r + w530770 F c' := by
      rw [w641680 _ (w900957.box _ hr _ w108071), w641680 _ hr, w641680 _ w108071]; norm_num
    have hy' : w530770 r (F ⊞₂ c') ≤ w530770 r F + w530770 r c' := by
      rw [w044525 r (F ⊞₂ c'), w368836.w627729 hi.symm w804405 w190356 (hNF _ w108071).2 (hNF _ hr).2,
        w044525 r F, w641680 _ hr, w044525 c' r]
      linarith
    have hcomm : R ⊞₂ F = r ⊞₂ (c ⊞₂ F) := by
      rw [hsplit, w800729]
      calc (c' ⊞₂ r) ⊞₂ F = F ⊞₂ (r ⊞₂ c') := by rw [w903466.w661912, w903466.w661912 c' r]
        _ = r ⊞₂ (F ⊞₂ c') := Top.w865419 hx      hy'
        _ = r ⊞₂ (c' ⊞₂ F) := by rw [w903466.w661912 F c']
    have hcF : w530770 c F = 0 := by
      rw [w044525]
      exact w993020 (w327966 (k, τ)).2 ((w883580.Cone.w005909 S (ha _)).w252960 _ (w327966 (k, τ)).1)
        ((w883580.Cone.w005909 S (ha _)).eqv.v062926 (w327966 (k, τ)).1) w190356
    have w652731 : 0 ≤ w530770 c r := w883580.Cone.w086207 S (ha _) (w327966 (k, τ)).1 ((hNF _ hr).2.w982659 w745764.1)
    have hcc : w530770 c c = w883580.Cone.v376252 p n (a (k, τ)) (a (k, τ)) := w883580.Cone.w789026 S (ha _) (ha _) (w327966 (k, τ)).1
    rw [hcomm]
    have h1 := w903466.w828581 c r (c ⊞₂ F)
    have h2 := Top.w387179 c F
    rw [← w206583, hcc] at h2
    linarith
  have w807491 : ∑ i, w883580.Cone.v376252 p n (a i) (a i) + w225675 F ^ 2 ≤ w530770 (y ⊞₂ F) (R ⊞₂ F) := by
    rw [w044525]
    have h1 := w903466.w828581 (R ⊞₂ F) y F
    have h2 : ∑ i, w530770 (R ⊞₂ F) (w255659 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ≤ w530770 (R ⊞₂ F) y :=
      w357961.w080701.w667358 _ _ _
    have h3 : ∑ i, w883580.Cone.v376252 p n (a i) (a i) ≤
        ∑ i, w530770 (R ⊞₂ F) (w255659 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) :=
      Finset.sum_le_sum fun i _ => by rw [w044525]; exact hci i
    linarith
  apply Top.w714819
  · rw [w903466.w909958, hny]
    linarith
  · rw [w903466.w909958, hnR, w845738]
    linarith

end Aux

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v930172 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, w849085 n (a i)) (w350689 : ∀ i j μ, a i j μ ≤ 1) (w254759 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (w118788 : ∀ k l τ, k ≠ l → w883580.Cone.v376252 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ}
    (w512847 : w369767 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (w745764 : w369767 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (w513829 : w369767 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    (w381257 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
        w.v886128.v439092 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) ⊞₂ w.v040221 P (w851296 w.W Z) =
      (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P n (∑ k, a (k, p.2)) (E' p)) ⊞₂
        w.v040221 P (w851296 w.W Z) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have hip := w052532.w116424 w hP a ha w350689 w254759 w118788 w512847 E' w745764 hi g w513829
    rw [w.w936106 hP w512847.1] at hip
    erw [← (w.v886128.core P).w740514 w512847.1] at hip
    simp only [w883580.w178017.v439092, dif_pos h7] at hip
    rw [← w883580.w544622, ((w.v886128.core P).w870966 _ _).1] at hip
    have key := w271449 (w.v886128.sys P h7) a ha w350689 w118788 w512847.1 E' w745764 hi g w513829 hip
    have w415429 := congrArg (w.v886128.core P).v133105 key
    erw [(w.v886128.core P).w046540, (w.v886128.core P).w046540, (w.v886128.core P).w740514 w512847.1] at w415429
    simp only [w883580.w544622] at w415429
    rw [w.w936106 hP w512847.1]
    simp only [w883580.w178017.v439092, dif_pos h7]
    exact w415429
  · simp only [w883580.w178017.v439092, dif_neg h7, w375732]

theorem w706410 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, w849085 n (a i)) (w350689 : ∀ i j μ, a i j μ ≤ 1) (w254759 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (w118788 : ∀ k l τ, k ≠ l → w883580.Cone.v376252 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ}
    (w512847 : w369767 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (w745764 : w369767 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (w513829 : w369767 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    w530770 (w381257 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.v886128.v439092 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.v040221 P (w851296 w.W Z)) = 0 := by
  refine le_antisymm (w052532.w116424 w hP a ha w350689 w254759 w118788 w512847 E' w745764 hi g w513829) ?_
  have hc := w044525 (w381257 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
      w.v886128.v439092 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.v040221 P (w851296 w.W Z))
  have h := w357961.w080701.w667358 (w.v040221 P (w851296 w.W Z)) Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
    w.v886128.v439092 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))
  have h0 : ∑ i : κ × (L ≃ₐ[ℚ] L), w530770 (w.v040221 P (w851296 w.W Z))
      (w.v886128.v439092 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hu, hind⟩ := w798968 E' w745764 hi g i
    rw [w.w936106 hP w512847.1]
    exact w.w514084 P (ha i) hu hind
  exact le_of_le_of_eq ((le_of_eq h0.symm).trans h) hc.symm

end w920300.v476373.w466250

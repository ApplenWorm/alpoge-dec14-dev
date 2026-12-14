module
public import P.M50558
public import P.M05742
public import P.M01645
public import P.M58996
public import P.M94857
public import P.M80661
public import P.M62551
public import P.M50030
public import P.M59184
public import P.M61418
public import P.M88747
public import P.M70893
public import P.M74183
public import P.M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w052702

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r κ : ℕ}


private theorem w390647 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (hb : w883580.w849085 n b) :
    w883580.w849085 n (a + b) := by
  obtain ⟨w845128, ⟨A, hA⟩, w015032, w276667⟩ := ha
  obtain ⟨w841755, ⟨B, hB⟩, w271599, w965372⟩ := hb
  refine ⟨fun m => (w845128 m).add (w841755 m), ⟨A + B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact add_le_add (hA m μ) (hB m μ)
  · exact add_le_add (w015032 m μ) (w271599 m μ)
  · rw [Pi.add_apply, w276667 m hm, w965372 m hm, add_zero]

private theorem w797619 (n : ℕ) : w883580.w849085 n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem w852382 {n : ℕ} {ι : Type} (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, w883580.w849085 n (a i)) : w883580.w849085 n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w797619 n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact w390647 (ha j (Finset.mem_insert_self j s))
      (ih fun i hi => ha i (Finset.mem_insert_of_mem hi))

private theorem w469567 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (G : w131897 → σ → ZMod (p ^ n))
    (hG : w369767 G) : w883580.Cone.v896483 S n (0 : σ → ℕ → ℝ → ℝ≥0) G = 0 := by
  have h := w883580.Cone.w273869 S (A := (0 : σ → ℕ → ℝ → ℝ≥0)) (fun _ => w797619 n) 0 hG
  rw [zero_smul, w903466.zero_smul'] at h
  exact h

private theorem w201588 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {ι : Type} (s : Finset ι)
    {A : ι → σ → ℕ → ℝ → ℝ≥0} (hA : ∀ i ∈ s, ∀ q, w883580.w849085 n (A i q)) {G : w131897 → σ → ZMod (p ^ n)}
    (hG : w369767 G) (x : W.M.F) :
    ∑ i ∈ s, w530770 x (w883580.Cone.v896483 S n (A i) G) ≤ w530770 x (w883580.Cone.v896483 S n (∑ i ∈ s, A i) G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w469567 S G hG]
  | insert j s hj ih =>
    have hs : ∀ q, w883580.w849085 n ((∑ i ∈ s, A i) q) := fun q => by
      rw [Finset.sum_apply q s A]
      exact w852382 s fun i hi => hA i (Finset.mem_insert_of_mem hi) q
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      w883580.Cone.w422331 S (hA j (Finset.mem_insert_self j s)) hs hG]
    have h1 := w903466.w828581 x (w883580.Cone.v896483 S n (A j) G) (w883580.Cone.v896483 S n (∑ i ∈ s, A i) G)
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    linarith

open w883580.Cone v767560 in
private theorem w109638 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ q, w883580.w849085 n (A q)) (hB : ∀ q, w883580.w849085 n (B q))
    (hAB : ∀ q m, ∀ μ ∈ v383305 p, A q m μ ≤ B q m μ) {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) {Γ : Type}
    {V : w131897 → Γ} (hV : Loc V) {Y : W.M.F} (hY : v050344 V Y) :
    w530770 (v896483 S n A E) Y ≤ w530770 (v896483 S n B E) Y := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ q, ∀ μ ∈ v383305 p, B q 0 μ ≤ ρ := by
    choose c hc using fun q => (hB q).2.1
    exact ⟨∑ q, c q, fun q μ _ => (hc q 0 μ).trans
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ q))⟩
  have hu := w339247 S hA
  have hy := w339247 S hB
  have hle : Le (v896483 S n A) (v896483 S n B) := w086902 S hA hB hAB
  have w726112 : Le (v896483 S n B) fun F => ρ • w851296 W F := w717079 S hB hρ
  have w315725 : Le (v896483 S n B) (v896483 S n B) := w086902 S hB hB fun _ _ _ _ => le_rfl
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have w736808 : DependsOn (v908891 E V) ((I₁ ∪ I₂ : Finset v642603) : Set v642603) :=
    w063112.w020749 hI₁ hI₂
  obtain ⟨C, J, w213934, hC, w413845⟩ := w945056 (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have w839042 : DependsOn C (J : Set v642603) := w063112.w963161 w413845
  have w500892 : Indep C (v908891 E V) := w188743 w839042 w736808 w213934.symm
  have hCE : Indep C E :=
    w500892.mono (w063112.w656511 C) (w063112.w918754 E V)
  have w634210 : Indep C V :=
    w500892.mono (w063112.w656511 C) (w063112.w240671 E V)
  have w323116 : w369767 (v908891 C E) := w250976.2 ⟨hC, hE, hCE⟩
  obtain ⟨A', w948971⟩ : ∃ A' : w131897 → σ → ZMod (p ^ n), A' = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : w369767 (v908891 A' C) := by
    have h := w369767.w153800 w323116.swap (fun c => -c)
    rw [w948971]
    simpa only [sub_eq_add_neg] using h
  have hA' : w369767 A' := hAC.v206528
  have w056778 : Indep A' C := hAC.v255836
  have w469562 : Indep E C := hCE.symm
  have w988657 : (fun ω => C ω + A' ω) = E := by
    funext ω
    rw [w948971]
    exact add_sub_cancel (C ω) (E ω)
  have w379295 : (fun ω => A' ω + id (C ω)) = E := by
    funext ω
    rw [w948971]
    exact sub_add_cancel (E ω) (C ω)
  have w589877 : w521195 (v896483 S n B A') := hy.w252960 A' hA'
  have w066804 : v050344 A' (v896483 S n B A') := hy.eqv.v062926 hA'
  have w001964 : w521195 (v896483 S n B E) := hy.w252960 E hE
  have w806578 : v050344 E (v896483 S n B E) := hy.eqv.v062926 hE
  have w415848 : w521195 (v896483 S n A C) := hu.w252960 C hC
  have hfC : v050344 C (v896483 S n A C) := hu.eqv.v062926 hC
  have w807590 : v050344 C (ρ • w851296 W C) := w181844.w979112 (w866599 hC.1) ρ
  have h1 : w530770 (v896483 S n A E) Y ≤ w530770 (v896483 S n A E ⊞₂ v896483 S n B A') Y := by
    have hb := w903466.w828581 Y (v896483 S n A E) (v896483 S n B A')
    have hp := w398690 hy w315725 hA' (hY.w982659 ⟨I₂, hI₂⟩)
    rw [w903466.w044525 Y (v896483 S n A E), w903466.w044525 Y (v896483 S n B A'), w903466.w044525 Y] at hb
    linarith
  have h2 : v896483 S n A E ⊞₂ v896483 S n B A' = v896483 S n A C ⊞₂ v896483 S n B A' := by
    have h := hle C A' hAC.swap
    rw [w988657] at h
    exact h
  have h0 : w530770 (ρ • w851296 W C) Y = 0 :=
    w145035 w634210 (w521195.smul (w386961 hC.1) ρ) w807590 hY
  have h3 : w530770 (v896483 S n A C ⊞₂ v896483 S n B A') Y ≤
      w530770 ((v896483 S n A C ⊞₂ v896483 S n B A') ⊞₂ ρ • w851296 W C) Y := by
    have hb := w903466.w828581 Y (v896483 S n A C ⊞₂ v896483 S n B A') (ρ • w851296 W C)
    rw [w903466.w044525 Y (v896483 S n A C ⊞₂ v896483 S n B A'), w903466.w044525 Y (ρ • w851296 W C),
      w903466.w044525 Y] at hb
    linarith
  have e1 : (v896483 S n A C ⊞₂ v896483 S n B A') ⊞₂ ρ • w851296 W C =
      v896483 S n A C ⊞₂ (v896483 S n B A' ⊞₂ ρ • w851296 W C) := by
    rw [w903466.w661912 (v896483 S n A C) (v896483 S n B A'), ← (w408906 w056778 w589877 w066804 hfC w807590).2]
    exact w181844.w867783 w056778 w589877 w066804 hfC w807590
  have e2 : v896483 S n B A' ⊞₂ ρ • w851296 W C = v896483 S n B E ⊞₂ ρ • w851296 W C := by
    have h := w548543 hy.eqv w726112 hA' w056778 id
    rw [w379295] at h
    exact h.symm
  have w694113 : v896483 S n A C ⊞₂ (v896483 S n B E ⊞₂ ρ • w851296 W C) =
      v896483 S n B E ⊞₂ (v896483 S n A C ⊞₂ ρ • w851296 W C) :=
    (w181844.w867783 w469562 w001964 w806578 hfC w807590).symm
  have w601808 : w851296 W C = w851296 W (w886509 J) :=
    (w036615.Is.top w413845).symm.trans
      (w036615.Is.top ((w063112.w420725).2 (w787874 J)))
  have hX : w521195 (v896483 S n A C ⊞₂ ρ • w851296 W C) := by
    have hk := w964890.w990904 (W := W) (hfC.w658189 w839042)
    have w195721 : w748083 (w851296 W (w886509 J)) :=
      ⟨J, (w866599 (w063112.w977788 J)).w658189 (w063112.w866709 J)⟩
    have h := (w524001 (w616543 J) ⟨w386961 (w063112.w977788 J), w195721⟩
      ⟨w114564.w555029 J, ⟨J, w114564.w732726 J⟩⟩ w415848 hk ρ).1
    rw [w601808]
    exact h
  have w711305 : v050344 C (v896483 S n A C ⊞₂ ρ • w851296 W C) := w181844.w005887 hfC w807590
  have h5 : w530770 (v896483 S n B E ⊞₂ (v896483 S n A C ⊞₂ ρ • w851296 W C)) Y = w530770 (v896483 S n B E) Y := by
    rw [w903466.w661912]
    exact w352282.w437832 w500892 hX w711305 (w806578.mono (w063112.w918754 E V))
      (hY.mono (w063112.w240671 E V))
  rw [h2] at h1
  rw [e1, e2, w694113, h5] at h3
  linarith

def w275559 (n : ℕ) (t : w228079 r) (Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)) (u : v617641) : W.M.F :=
  w381257 Finset.univ fun k : Fin κ => w497057 S n t (fun ω => Z ω k) u

def w908245 (r : ℕ) (U : Set ℝ) : w228079 r := fun i => w883580.v108763 (r - (i : ℕ)) U

def w573649 (r : ℕ) (U : Set ℝ) : w228079 r := fun _ => w883580.v108763 r U


private def w272669 (u : v617641) (t : w228079 r) : Fin κ × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  match u with
  | none => fun q => t (Fin.rev q.2)
  | some _ => fun q => t q.2

private def w946496 {n : ℕ} (u : v617641) (Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)) :
    w131897 → Fin κ × Fin (r + 1) → ZMod (p ^ n) :=
  match u with
  | none => fun ω q => Z ω q.1 q.2
  | some v => fun ω q => w786356 (v : ZMod (p ^ n)) (Z ω q.1) q.2

private def w839386 {R : Type} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun := w786356 s
  invFun := w786356 (-s)
  left_inv z := by
    simp only [w786356, Matrix.mulVec_mulVec, w700195, neg_add_cancel, w582252, Matrix.one_mulVec]
  right_inv z := by
    simp only [w786356, Matrix.mulVec_mulVec, w700195, add_neg_cancel, w582252, Matrix.one_mulVec]

private theorem w887604 {n : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (u : v617641) :
    w369767 (w946496 u Z) := by
  cases u with
  | none =>
    exact w063112.w523873 w512847 (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  | some v =>
    have h := w063112.w523873 w512847 (Equiv.piCongrRight fun _ : Fin κ => w839386 r (v : ZMod (p ^ n)))
    exact w063112.w523873 h (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm

private theorem w895452 {n : ℕ} {t : w228079 r} (ht : w192414 n t) (u : v617641) (q : Fin κ × Fin (r + 1)) :
    w883580.w849085 n (w272669 u t q) := by
  cases u <;> exact ht _

private theorem w257187 {n : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {t : w228079 r}
    (ht : w192414 n t) (u : v617641) :
    w275559 S n t Z u = w883580.Cone.v896483 S n (w272669 u t) (w946496 u Z) := by
  classical
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun q ω => w946496 u Z ω q) (w887604 w512847 u)
  unfold w883580.Cone.v896483
  rw [w062227.w010747 w900957 fun q => hmem q _ (w883580.Cone.w616143 S (w895452 ht u q))]
  cases u <;> rfl

theorem w003311 {m n : ℕ} (hmn : m ≤ n) {U : Set ℝ} (hU : MeasurableSet U) :
    w883580.w849085 n (w883580.v108763 m U) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w883580.v108763
    split_ifs
    · exact measurable_one.indicator hU
    · exact measurable_const
  · unfold w883580.v108763
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    · exact zero_le_one
  · unfold w883580.v108763
    by_cases h : j + 1 < m
    · simp [h, show j < m by omega]
    · simp only [h, ↓reduceIte]
      positivity
  · unfold w883580.v108763
    simp [show ¬ j < m by omega]

theorem w700128 (m : ℕ) (U : Set ℝ) (j : ℕ) (μ : ℝ) : w883580.v108763 m U j μ ≤ 1 := by
  unfold w883580.v108763
  split_ifs
  · by_cases hμ : μ ∈ U
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  · exact zero_le_one

theorem w693499 {n : ℕ} {ι : Type} (s : Finset ι) {t : ι → w228079 r} (ht : ∀ i ∈ s, w192414 n (t i)) :
    w192414 n (∑ i ∈ s, t i) := by
  intro i
  have h : (∑ j ∈ s, t j) i = ∑ j ∈ s, t j i := Finset.sum_apply i s t
  rw [h]
  exact w852382 s fun j hj => ht j hj i

theorem w934449 {n : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {ι : Type}
    (s : Finset ι) {t : ι → w228079 r} (ht : ∀ i ∈ s, w192414 n (t i)) (u : v617641) (x : W.M.F) :
    ∑ i ∈ s, w530770 x (w275559 S n (t i) Z u) ≤ w530770 x (w275559 S n (∑ i ∈ s, t i) Z u) := by
  have hrows : w272669 u (∑ i ∈ s, t i) = ∑ i ∈ s, w272669 (κ := κ) u (t i) := by
    funext q
    cases u <;> simp [w272669, Finset.sum_apply]
  calc ∑ i ∈ s, w530770 x (w275559 S n (t i) Z u)
      = ∑ i ∈ s, w530770 x (w883580.Cone.v896483 S n (w272669 u (t i)) (w946496 u Z)) :=
        Finset.sum_congr rfl fun i hi => by rw [w257187 S w512847 (ht i hi) u]
    _ ≤ w530770 x (w883580.Cone.v896483 S n (∑ i ∈ s, w272669 u (t i)) (w946496 u Z)) :=
        w201588 S s (fun i hi q => w895452 (ht i hi) u q) (w887604 w512847 u) x
    _ = w530770 x (w275559 S n (∑ i ∈ s, t i) Z u) := by
        rw [w257187 S w512847 (w693499 s ht) u, hrows]

theorem w358186 {n : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {a b : w228079 r}
    (ha : w192414 n a) (hb : w192414 n b) (hab : ∀ i j, ∀ μ ∈ v383305 p, a i j μ ≤ b i j μ) {Γ : Type} {V : w131897 → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : v050344 V Y) :
    w530770 Y (w275559 S n a Z (some 0)) ≤ w530770 Y (w275559 S n b Z (some 0)) := by
  rw [w257187 S w512847 ha, w257187 S w512847 hb, w044525 Y, w044525 Y]
  exact w109638 S (w895452 ha (some 0)) (w895452 hb (some 0)) (fun q m μ hμ => hab q.2 m μ hμ)
    (w887604 w512847 _) hV hY

theorem w019928 {n : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {t : w228079 r}
    (ht : w192414 n t) {η : ℕ → ℝ → ℝ≥0} (hη : w883580.w849085 n η) (hle : ∀ i j μ, t i j μ ≤ η j μ) (u : v617641)
    {Γ : Type} {V : w131897 → Γ} (hV : Loc V) {Y : W.M.F} (hY : v050344 V Y) :
    w530770 Y (w275559 S n t Z u) ≤ w530770 Y (w275559 S n (fun _ => η) Z (some 0)) := by
  have hc : w192414 n (fun _ : Fin (r + 1) => η) := fun _ => hη
  have w806963 : ∀ k, w369767 fun ω => Z ω k := fun k =>
    w512847.comp (w904530 (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have w925635 : w275559 S n (fun _ => η) Z u = w275559 S n (fun _ => η) Z (some 0) := by
    unfold w275559
    congr 1
    funext k
    rw [w974247 S hc (fun _ => rfl) (w806963 k) u, w974247 S hc (fun _ => rfl) (w806963 k) (some 0)]
  rw [← w925635, w257187 S w512847 ht, w257187 S w512847 hc, w044525 Y, w044525 Y]
  refine w109638 S (w895452 ht _) (w895452 hc _) (fun q m μ _ => ?_) (w887604 w512847 _) hV hY
  cases u <;> exact hle _ _ _

end w920300.Filter.w052702

module

public import P.M68287
public import P.M85189
public import P.M05742
public import P.M56884
public import P.M27585
public import P.M62930
public import P.M62551
public import P.M14974
public import P.M26091
public import P.M74183
public import P.M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w837589

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

private theorem w253172 {a b : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (hb : w883580.w849085 n b) :
    w883580.w849085 n (a + b) := by
  obtain ⟨ham, ⟨w672824, w674354⟩, w960052, hza⟩ := ha
  obtain ⟨w367314, ⟨w808137, w287275⟩, hmb, hzb⟩ := hb
  refine ⟨fun m => (ham m).add (w367314 m), ⟨w672824 + w808137, fun m μ => add_le_add (w674354 m μ) (w287275 m μ)⟩,
    fun m μ => add_le_add (w960052 m μ) (hmb m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hza m hm, hzb m hm, add_zero]

private theorem w854633 : w192414 n (0 : w228079 r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem w067760 {κ : Type} (l : List κ) (m : κ → w228079 r) (hm : ∀ k, w192414 n (m k)) :
    w192414 n (l.map m).sum := by
  induction l with
  | nil => exact w854633
  | cons k l ih => exact fun i => w253172 (hm k i) (ih i)

private theorem w355968 {Z' : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hZ' : w369767 Z') (v : v617641) :
    w497057 S n (0 : w228079 r) Z' v = 0 := by
  have h0 : (0 : w228079 r) = (0 : ℝ≥0) • (0 : w228079 r) := (_root_.zero_smul ℝ≥0 (0 : w228079 r)).symm
  rw [h0, w802653 S w854633 0 hZ' v, w903466.v720974]

private theorem w383092 {Z' : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hZ' : w369767 Z') {κ : Type}
    (l : List κ) (m : κ → w228079 r) (hm : ∀ k, w192414 n (m k)) (hc : ∀ k i, m k i = m k 0) (v : v617641)
    (u : κ → v617641) :
    w497057 S n (l.map m).sum Z' v = (l.map fun k => w497057 S n (m k) Z' (u k)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simpa using w355968 S hZ' v
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [w758648 S (hm k) (w067760 l m hm) hZ' v, ih, w974247 S (hm k) (hc k) hZ' v,
      w974247 S (hm k) (hc k) hZ' (u k)]

private theorem w136272 {Z' : w131897 → Fin (r + 1) → ZMod (p ^ n)} {I J : Set ℝ} (hIJ : I ⊆ J)
    {x : W.M.F} (hx : w304091 (w943132 S n Z' I) x) : w304091 (w943132 S n Z' J) x := by
  induction hx with
  | pt h =>
    obtain ⟨t, v, ht, hI, rfl⟩ := h
    exact w304091.pt ⟨t, v, ht, fun i j μ hμ => hI i j μ fun h => hμ (hIJ h), rfl⟩
  | box _ _ ihx ihy => exact w304091.box ihx ihy

private theorem w965800 {Z' : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hZ' : w369767 Z') {I : Set ℝ}
    (l : List W.M.F) (hl : ∀ x ∈ l, w304091 (w943132 S n Z' I) x) :
    w304091 (w943132 S n Z' I) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact w304091.pt ⟨0, none, w854633, fun _ _ _ _ => rfl, (w355968 S hZ' none).symm⟩
  | cons x l ih =>
    exact w304091.box (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem w109497 {Γ : Type} {Z' : w131897 → Γ} (l : List W.M.F) (hl : ∀ x ∈ l, v050344 Z' x) :
    v050344 Z' (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact v887503.w918122 Z'
  | cons x l ih =>
    exact w849039.w005887 (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem w695278 (a : ℝ) (B : Set ℝ) {e e' : ℕ} (w713276 : e ≠ e') :
    Disjoint (w861882 a B e) (w861882 a B e') := by
  rw [Set.disjoint_left]
  intro μ h h'
  have h1 : |a - e * μ| < μ / 3 := h.2
  have h2 : |a - e' * μ| < μ / 3 := h'.2
  obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
  obtain ⟨w126279, w492960⟩ := abs_lt.mp h2
  have hμ : 0 < μ := by linarith
  rcases Nat.lt_or_gt_of_ne w713276 with hl | hl
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith

theorem w403629 (hW : w883580.w356041) (hn : 1 ≤ n) (L : w325693 p n) {B : Set ℝ} (hB : w129042 L B)
    {w427199 : w228079 r} (w245137 : w192414 n w427199) (w406952 : ∀ i j μ, μ ∉ w118222 L.a → w427199 i j μ = w427199 0 j μ)
    {Z₁ : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w890806 : w369767 fun ω => (Z ω, Z₁ ω)) (s : v617641) (u : ℕ → v617641) :
    w494603 S L B Z s u ⊞₂ w497057 S n w427199 Z₁ s =
      ((w497057 S n (w186447 r L.a L.b L.c) Z s ⊞₂ w497057 S n (w315448 (w118222 L.a) w427199) Z₁ s) ⊞₂
          w381257 (w884317 L.a L.lo) (fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e) ⊞₂
            w497057 S n (w315448 (w861882 L.a B e) w427199) Z₁ (u e))) ⊞₂
        (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s ⊞₂ w497057 S n (w315448 (w058728 L.a L.lo B) w427199) Z₁ s) := by
  classical
  have w536209 : MeasurableSet B := hB.1
  have w641926 : w369767 Z₁ := w890806.snd
  have w512847 : w369767 Z := w890806.v206528
  have hI : Indep Z₁ Z := (w369767.v255836 w890806).symm
  set E := w884317 L.a L.lo with hE
  have w262958 : MeasurableSet (⋃ e ∈ E, w861882 L.a B e) :=
    Finset.measurableSet_biUnion _ fun e _ => w418294 w536209 e
  have w403411 : MeasurableSet (w118222 L.a) := w008887 _
  have w907243 : MeasurableSet (w058728 L.a L.lo B) := w235003 w536209
  have w107961 : Disjoint (w118222 L.a) (⋃ e ∈ E, w861882 L.a B e) := by
    rw [Set.disjoint_left]
    intro μ h1 h2
    simp only [Set.mem_iUnion] at h2
    obtain ⟨e, _, he⟩ := h2
    exact he.1.2 h1
  have w527116 : w192414 n (w315448 (w118222 L.a) w427199) := w786418 w403411 w245137
  have hMU : w192414 n (w315448 (⋃ e ∈ E, w861882 L.a B e) w427199) := w786418 w262958 w245137
  have w262441 : ∀ e, w192414 n (w315448 (w861882 L.a B e) w427199) := fun e => w786418 (w418294 w536209 e) w245137
  have hMr : w192414 n (w315448 (w058728 L.a L.lo B) w427199) := w786418 w907243 w245137
  have w446212 : w192414 n (w315448 (w118222 L.a) w427199 + w315448 (⋃ e ∈ E, w861882 L.a B e) w427199) :=
    fun i => w253172 (w527116 i) (hMU i)
  have w326237 : ∀ e (i : Fin (r + 1)), w315448 (w861882 L.a B e) w427199 i = w315448 (w861882 L.a B e) w427199 0 := by
    intro e i
    funext j μ
    simp only [w315448]
    by_cases h : μ ∈ w861882 L.a B e
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact w406952 i j μ h.1.2
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have w998640 : w427199 = w315448 (w118222 L.a) w427199 + w315448 (⋃ e ∈ E, w861882 L.a B e) w427199 + w315448 (w058728 L.a L.lo B) w427199 := by
    funext i j μ
    simp only [Pi.add_apply, w315448]
    show w427199 i j μ = (w118222 L.a).indicator (w427199 i j) μ + (⋃ e ∈ E, w861882 L.a B e).indicator (w427199 i j) μ +
      (w118222 L.a ∪ ⋃ e ∈ E, w861882 L.a B e)ᶜ.indicator (w427199 i j) μ
    by_cases h1 : μ ∈ w118222 L.a
    · have h2 : μ ∉ ⋃ e ∈ E, w861882 L.a B e := fun h => Set.disjoint_left.mp w107961 h1 h
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (show μ ∉ (w118222 L.a ∪ ⋃ e ∈ E, w861882 L.a B e)ᶜ from fun h => h (Or.inl h1)),
        add_zero, add_zero]
    · by_cases h2 : μ ∈ ⋃ e ∈ E, w861882 L.a B e
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (show μ ∉ (w118222 L.a ∪ ⋃ e ∈ E, w861882 L.a B e)ᶜ from fun h => h (Or.inr h2)),
          zero_add, add_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem (show μ ∈ (w118222 L.a ∪ ⋃ e ∈ E, w861882 L.a B e)ᶜ from fun h => h.elim h1 h2),
          zero_add, zero_add]
  have w365785 : w315448 (⋃ e ∈ E, w861882 L.a B e) w427199 = (E.toList.map fun e => w315448 (w861882 L.a B e) w427199).sum := by
    funext i j μ
    rw [Finset.sum_map_toList]
    simp only [Finset.sum_apply, w315448]
    exact Finset.indicator_biUnion_apply E (fun e => w861882 L.a B e)
      (fun e _ e' _ w713276 => w695278 L.a B w713276) μ
  have hM : w497057 S n w427199 Z₁ s = (w497057 S n (w315448 (w118222 L.a) w427199) Z₁ s ⊞₂
      w497057 S n (w315448 (⋃ e ∈ E, w861882 L.a B e) w427199) Z₁ s) ⊞₂ w497057 S n (w315448 (w058728 L.a L.lo B) w427199) Z₁ s := by
    calc w497057 S n w427199 Z₁ s
        = w497057 S n (w315448 (w118222 L.a) w427199 + w315448 (⋃ e ∈ E, w861882 L.a B e) w427199 + w315448 (w058728 L.a L.lo B) w427199) Z₁ s :=
          congrArg (fun t : w228079 r => w497057 S n t Z₁ s) w998640
      _ = _ := by rw [w758648 S w446212 hMr w641926 s, w758648 S w527116 hMU w641926 s]
  have w798806 : w497057 S n (w315448 (w118222 L.a) w427199) Z₁ s ⊞₂ w497057 S n (w315448 (⋃ e ∈ E, w861882 L.a B e) w427199) Z₁ s =
      w497057 S n (w315448 (w118222 L.a) w427199 + w315448 (⋃ e ∈ E, w861882 L.a B e) w427199) Z₁ s :=
    (w758648 S w527116 hMU w641926 s).symm
  have w032132 : w497057 S n (w315448 (⋃ e ∈ E, w861882 L.a B e) w427199) Z₁ s =
      w381257 E (fun e => w497057 S n (w315448 (w861882 L.a B e) w427199) Z₁ (u e)) := by
    rw [w365785, w383092 S w641926 _ _ w262441 w326237 s u]
    rfl
  have w023467 : v050344 Z (w497057 S n (w186447 r L.a L.b L.c) Z s) := w119199 S (w599229.w303855 L) w512847 s
  have hFc : v050344 Z (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s) := w119199 S (w599229.w368586 L w536209) w512847 s
  have hFE : v050344 Z (w381257 E fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) := by
    refine w109497 _ fun x hx => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact w119199 S (w599229.w561073 L w536209 e) w512847 (u e)
  have w807147 := w328026 S w527116 w641926 s
  have w679236 := w328026 S hMU w641926 s
  have w271105 := w328026 S hMr w641926 s
  have w756342 : w521195 (w497057 S n (w315448 (w118222 L.a) w427199) Z₁ s ⊞₂ w497057 S n (w315448 (⋃ e ∈ E, w861882 L.a B e) w427199) Z₁ s) := by
    rw [w798806]; exact w328026 S w446212 w641926 s
  have w947730 : w521195 ((w497057 S n (w315448 (w118222 L.a) w427199) Z₁ s ⊞₂ w497057 S n (w315448 (⋃ e ∈ E, w861882 L.a B e) w427199) Z₁ s) ⊞₂
      w497057 S n (w315448 (w058728 L.a L.lo B) w427199) Z₁ s) := by
    rw [← hM]; exact w328026 S w245137 w641926 s
  have w393951 := w119199 S w527116 w641926 s
  have w651203 := w119199 S hMU w641926 s
  have w978978 := w119199 S hMr w641926 s
  have w563147 := (w986775 hI w756342 w271105 w947730 (w849039.w005887 w393951 w651203) w978978 (w849039.w005887 w023467 hFE) hFc).2.2
  have w866331 := (w986775 hI w807147 w679236 w756342 w393951 w651203 w023467 hFE).2.2
  have w723378 := w431973 S hW hn w890806 E (fun e => w861882 L.a B e) (fun e => w418294 w536209 e)
    (fun e _ e' _ w713276 => w695278 L.a B w713276) (fun e => w130026 r L.a L.c L.w675108 B e)
    (fun e => w315448 (w861882 L.a B e) w427199) (fun e => w599229.w561073 L w536209 e) w262441
    (fun e i j μ h => Set.indicator_of_notMem h _) (fun e i j μ h => Set.indicator_of_notMem h _) u
  simp only [w494603]
  rw [hM, w661912 _ (_ ⊞₂ w497057 S n (w315448 (w058728 L.a L.lo B) w427199) Z₁ s), ← w563147, ← w866331,
    w661912 (w497057 S n (w315448 (w118222 L.a) w427199) Z₁ s), w661912 (w497057 S n (w315448 (w058728 L.a L.lo B) w427199) Z₁ s),
    w661912 (w497057 S n (w315448 (⋃ e ∈ E, w861882 L.a B e) w427199) Z₁ s), w032132, w723378]

end w920300.w651662.w837589

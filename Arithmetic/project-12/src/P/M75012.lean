module

public import P.M66848
public import P.M07424
import P.M19788
import P.M83908

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open w693706
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset w656522} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem w617761 (s : w911996 w656522 ρ κ) (j : ℕ) : w219733 s I E j = fun v a => w240809 s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem w281878 [Nonempty ρ] {s : w911996 w656522 ρ κ} {Q : w142571 w656522 → Prop} (hs : s.v225906 Q) {j : ℕ} (hj : #I ≤ j) :
    w158275 s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := w731238.v221347 hj
  refine Function.ne_iff.2 ⟨w315550 s I E j r i ω, ?_⟩
  simp [w465600, hi]

theorem w192760 (s : w911996 w656522 ρ κ) (j : ℕ) : Integral (w158275 s I E j) := w803512

theorem w784080 {s : w911996 w656522 ρ κ} {j n : ℕ} {τ} (h : w136502 s I E j n τ ≠ 0) :
    ∑ i, w297801 τ i = n ∧ ∑ r, w110606 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := w561592 h
  exact ⟨ho.v345744 ▸ w391366 i, ho.row ▸ w391366 r⟩

private def w128037 (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem w941838 (E : Finset ℝ) : 0 ≤ w128037 E := sum_nonneg fun _ _ => abs_nonneg _

private theorem w433184 {e : ℝ} (he : e ∈ E) : e ≤ w128037 E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem w111061 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.w844658 (w420562 E j L) ∧ Flat.w844658 (w420562 E j L) ≤ L + K * v489123 j := by
  refine ⟨Real.pi * w128037 E, fun j L hL => ?_⟩
  have hd : dist (0 : v297605) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (w420562 E j L)).isBounded
  have hδ : 0 ≤ w128037 E * v489123 j := mul_nonneg (w941838 E) (w529570 j).le
  rw [w661398]
  refine ⟨hd.ge.trans (w976448 hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := w268418 (K := Set.range (w420562 E j L)) (Set.finite_range ![(0 : v297605), !₂[0, L]]).isBounded hδ ?_
  · rwa [← w661398 ![(0 : v297605), !₂[0, L]], w646768, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [w420562] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [w420562] using hδ⟩
  · have he : 0 ≤ e * v489123 j := mul_nonneg (hE e e.2).le (w529570 j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (w433184 e.2) (w529570 j).le)⟩
    simp [w420562, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section w483221
variable {s : w911996 w656522 ρ κ} {j n : ℕ} {τ : w992292 E → κ ⊕ ρ → ℕ}

private theorem w106410 (hs : s.v225906 (v349236 I E)) (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w462933 (w136502 s I E j n τ) (fun e : E => e * v489123 j) (w128037 E * v489123 j)
      (w188700 (w136502 s I E j n τ)) (w794991 _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := w664834 hn h
  exact w500221 (fun c => (hs.1 c).2.1.mono) (w941838 E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, w433184 he⟩) h

private theorem w785888 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) : w539481 (w136502 s I E j n τ) (.inl false) ≤
    w539481 (w136502 s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (w803578 hn h).trans (add_le_add_left (w182835 h) _)

private def w184353 (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset w656522) (E : Finset ℝ) : ℝ :=
  w128037 E ^ 2 * (2 * (Real.log (Fintype.card (v176951 I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem w757056 : 0 ≤ w184353 ρ κ I E := by
  unfold w184353
  positivity

private theorem w651403 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) (b : Bool) :
    w539481 (w136502 s I E j n τ) (.inl b) * (w128037 E * v489123 j) ^ 2 ≤ w184353 ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : w539481 (w136502 s I E j n τ) (.inl b) ≤
      n * (w156585 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [w803578 hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [w961759 hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (w156585 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * v489123 j ^ 2 ≤
      2 * (Real.log (Fintype.card (v176951 I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [w541717 I j, mul_le_mul_of_nonneg_left (w490731 j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (w128037 E)))
  rw [w184353]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (w128037 E * v489123 j))]

private theorem w634688 (hs : s.v225906 (v349236 I E)) (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w740093 (w136502 s I E j n τ) (fun e : E => e * v489123 j) ≤
      ∑ c, w297801 τ c * w514920 (s.x c) I j + w128037 E * Real.log (Fintype.card κ) * n :=
  w019514 (fun c => (hs.1 c).2.1) (w941838 E) (fun _ => w433184) hn h

private theorem w495522 (hs : s.v225906 (v349236 I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → w136502 s I E j n τ ≠ 0 →
    n * L * (w156585 I j + Real.log (Fintype.card ρ)) + ∑ i, w297801 τ i * w514920 (s.x i) I j - D ≤ f →
    w739545 (w136502 s I E j n τ) (w420562 E j L) (f - 1)
      (w539481 (w136502 s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have w406952 : 0 ≤ w128037 E * c := mul_nonneg (w941838 E) hc
  have hq := w757056 (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (w128037 E * c + c + w184353 ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have w125360 := (w106410 hs hn h).w717044 (D := D + w128037 E * c * n + 1) hL (by positivity) (by positivity)
    (w785888 hn h) (w651403 hn h)
  rw [← w837916] at w125360
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (w961759 hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (w680041 k)) _)
    (w125360 G (by linarith [w634688 hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg w406952 hc) hq)]

end w483221

theorem w106465 {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → w136502 s I E j n τ ≠ 0 →
    G.val (w156992 (w136502 s I E j n τ) (w420562 E j L)) ≤
      n * L * (w156585 I j + ∑ r, Real.negMulLog (w110606 τ r / n)) +
        ∑ i, w297801 τ i * w514920 (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + w128037 E * Real.log (Fintype.card κ) + w184353 ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [w837916]
  linarith [(w106410 hs hn h).w645339 G hL, w785888 hn h, w634688 hs hn h,
    w651403 hn h false, mul_le_mul_of_nonneg_left (w124274 hn h) (zero_le_one.trans hL)]

open Classical in
private theorem w825585 (C : w039973) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → v297605} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.w844658 y) (w125360 : w739545 T y (C.F.val (w156992 T y) - 1) (w539481 T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (w156992 T y) - w816101 C.F.tov412880 ℓ (Flat.w844658 y) T y) ≤ h + j :=
  w551661 C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy w125360 (fun a => hh a _ (by simp)) S hS

theorem w620324 (C : w039973) {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → w136502 s I E j n τ ≠ 0 →
      n * L * (w156585 I j + Real.log (Fintype.card ρ)) + ∑ i, w297801 τ i * w514920 (s.x i) I j - D ≤
        C.F.val (w156992 (w136502 s I E j n τ) (w420562 E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = w110606 τ r) ∧
        (∀ i, ∑ r, π r i = w297801 τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (w156992 (w136502 s I E j n τ) (w420562 E j L)) -
          w816101 C.F.tov412880 ℓ (Flat.w844658 (w420562 E j L)) (w136502 s I E j n τ) (w420562 E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (w110606 τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK, w125360⟩ := w495522 hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, w908846⟩ := w324015 hn h
  have hν (a : ρ) : ∑ c, w802733 r i a c = w110606 τ a := (w014287 r i a).trans (congrFun ho.row a)
  refine ⟨w802733 r i, fun a c h0 => w180699.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (w018008 r i c).trans (congrFun ho.v345744 c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := w664834 hn h
  obtain ⟨_, hV⟩ := w111061 (hs.1 c).2.2.1
  have w262360 : 0 < L := by linarith
  have hA := w825585 C w938671 h (by positivity) (w262360.trans_le (hV j L w262360.le).1)
    (w125360 j n L D _ τ hL hn hD h hf) w908846 S hS
  have w463900 : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have w220781 : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [w426797, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end w357961.v174784

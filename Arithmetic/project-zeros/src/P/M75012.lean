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
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  {I : Finset w656522} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem w617761 (s : w911996 w656522 ρ κ) (j : ℕ) : w219733 s I E j = fun v a => w240809 s I E j v a.1 := by
  funext v a
  rcases v with (_ | _) | _ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

theorem w281878 [Nonempty ρ] {s : w911996 w656522 ρ κ} {Q : w142571 w656522 → Prop} (hs : s.v225906 Q) {j : ℕ}
    (hj : #I ≤ j) :
    w158275 s I E j ≠ 0 := by
  intro h0
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := w731238.v221347 hj
  have := congrFun h0 (w315550 s I E j r i ω)
  rw [w465600, hi r] at this
  simp at this

theorem w192760 (s : w911996 w656522 ρ κ) (j : ℕ) : Integral (w158275 s I E j) :=
  w803512

theorem w784080 {s : w911996 w656522 ρ κ} {j n : ℕ} {τ} (h : w136502 s I E j n τ ≠ 0) :
    ∑ i, w297801 τ i = n ∧ ∑ r, w110606 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := w561592 h
  exact ⟨by rw [← ho.v345744, w391366], by rw [← ho.row, w391366]⟩

private def w128037 (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem w941838 (E : Finset ℝ) : 0 ≤ w128037 E :=
  sum_nonneg fun e _ => abs_nonneg e

private theorem w433184 {e : ℝ} (he : e ∈ E) : e ≤ w128037 E :=
  (le_abs_self e).trans (single_le_sum (f := fun e => |e|) (fun e _ => abs_nonneg e) he)

theorem w111061 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.w844658 (w420562 E j L) ∧ Flat.w844658 (w420562 E j L) ≤ L + K * v489123 j := by
  refine ⟨Real.pi * w128037 E, fun j L hL => ?_⟩
  have hw : 0 ≤ v489123 j := Real.sqrt_nonneg _
  have hδ := mul_nonneg (w941838 E) hw
  have w903384 : dist (0 : v297605) !₂[0, L] = L := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq hL]
  have hp := w646768 (0 : v297605) !₂[0, L]
  rw [w661398, w903384] at hp
  rw [w661398]
  refine ⟨w903384.symm.le.trans (w976448 (Set.finite_range _).isBounded ⟨.inl false, rfl⟩
    ⟨.inl true, rfl⟩), ?_⟩
  have := w268418 (K := Set.range (w420562 E j L))
    (Set.finite_range ![0, !₂[0, L]]).isBounded hδ ?_
  · linarith
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨_, ⟨0, rfl⟩, by simpa [w420562] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [w420562] using hδ⟩
  · refine ⟨_, ⟨0, rfl⟩, ?_⟩
    simpa [w420562, EuclideanSpace.norm_eq, Fin.sum_univ_two, 
      Real.sqrt_sq (mul_nonneg (hE e e.2).le hw)] using
      mul_le_mul_of_nonneg_right (w433184 e.2) hw

section w483221
variable {s : w911996 w656522 ρ κ} {j n : ℕ} {τ : w992292 E → κ ⊕ ρ → ℕ}

private theorem w106410 (hs : s.v225906 (v349236 I E)) (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w462933 (w136502 s I E j n τ) (fun e : E => e * v489123 j) (w128037 E * v489123 j)
      (w188700 (w136502 s I E j n τ)) (w794991 _) := by
  obtain ⟨-, i, -, -⟩ := w561592 h
  exact w500221 (fun c => (hs.1 c).2.1.mono) (w941838 E)
    (fun e he => ⟨((hs.1 (i ⟨0, hn⟩)).2.2.1 e he).le, w433184 he⟩) h

private theorem w785888 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w539481 (w136502 s I E j n τ) (.inl false) ≤
    w539481 (w136502 s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) := by
  linarith [w803578 hn h, w182835 h]

private def w184353 (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset w656522) (E : Finset ℝ) : ℝ :=
  w128037 E ^ 2 * (2 * (Real.log (Fintype.card (v176951 I)) + Real.log (Fintype.card ρ) +
    Real.log (Fintype.card κ)))

private theorem w651403 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) (b : Bool) :
    w539481 (w136502 s I E j n τ) (.inl b) * (w128037 E * v489123 j) ^ 2 ≤ w184353 ρ κ I E * n := by
  have h1 := Real.log_natCast_nonneg (Fintype.card ρ)
  have h2 := Real.log_natCast_nonneg (Fintype.card κ)
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have hL : w539481 (w136502 s I E j n τ) (.inl b) ≤
      n * (w156585 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    cases b
    · linarith [w803578 hn h, mul_nonneg hn' h1]
    · linarith [w961759 hn h, mul_nonneg hn' h2]
  have hc : 0 ≤ (n : ℝ) * w128037 E ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (w541717 I j) hc
  have h4 := mul_le_mul_of_nonneg_left (w490731 j) (mul_nonneg hc (add_nonneg h1 h2))
  have h5 := mul_le_mul_of_nonneg_right hL (sq_nonneg (w128037 E * v489123 j))
  unfold w184353
  linarith

private theorem w634688 (hs : s.v225906 (v349236 I E)) (hn : 0 < n)
    (h : w136502 s I E j n τ ≠ 0) :
    w740093 (w136502 s I E j n τ) (fun e : E => e * v489123 j) ≤
      ∑ c, w297801 τ c * w514920 (s.x c) I j + w128037 E * Real.log (Fintype.card κ) * n :=
  w019514 (fun c => (hs.1 c).2.1) (w941838 E) (fun _ he => w433184 he) hn h

private theorem w495522 (hs : s.v225906 (v349236 I E)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → w136502 s I E j n τ ≠ 0 →
    n * L * (w156585 I j + Real.log (Fintype.card ρ)) + ∑ i, w297801 τ i * w514920 (s.x i) I j - D ≤ f →
    w739545 (w136502 s I E j n τ) (w420562 E j L) (f - 1)
      (w539481 (w136502 s I E j n τ) (.inl true) - K * (D + n) / L) := by
  have hc := Real.log_natCast_nonneg (Fintype.card κ)
  have hM := w941838 E
  have hQ : 0 ≤ w184353 ρ κ I E := by unfold w184353; positivity
  have w406952 := mul_nonneg hM hc
  refine ⟨4 * (1 + w128037 E * Real.log (Fintype.card κ) + Real.log (Fintype.card κ) +
    w184353 ρ κ I E), by linarith, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have w125360 := (w106410 hs hn h).w717044 (D := D + w128037 E * Real.log (Fintype.card κ) * n + 1)
    (δ := n * Real.log (Fintype.card κ)) (Q := w184353 ρ κ I E * n) hL
    (by nlinarith [mul_nonneg w406952 (Nat.cast_nonneg (α := ℝ) n)]) (by positivity) (w785888 hn h)
    (w651403 hn h)
  rw [← w837916 E j L] at w125360
  have h2 := mul_le_mul_of_nonneg_left (w961759 hn h) (by linarith : (0 : ℝ) ≤ L)
  have h3 := w634688 hs hn h
  intro G hG A _ _ _ k
  refine le_trans ?_ (w125360 G (by linarith) A k)
  gcongr _ + (_ - ?_ / _) * _
  all_goals nlinarith [w680041 k, mul_nonneg w406952 hD, mul_nonneg hc hD, mul_nonneg hQ hD]

end w483221

theorem w106465 {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) :
    ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → w136502 s I E j n τ ≠ 0 →
    G.val (w156992 (w136502 s I E j n τ) (w420562 E j L)) ≤
      n * L * (w156585 I j + ∑ r, Real.negMulLog (w110606 τ r / n)) +
        ∑ i, w297801 τ i * w514920 (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + w128037 E * Real.log (Fintype.card κ) +
    w184353 ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  have h1 := (w106410 hs hn h).w645339 G hL
  rw [← w837916 E j L] at h1
  have h2 := mul_le_mul_of_nonneg_left (w124274 hn h) (by linarith : (0 : ℝ) ≤ L)
  linarith [w785888 hn h, w634688 hs hn h, w651403 hn h false]

open Classical in
private theorem w825585 (C : w039973) {E : Type} [Fintype E] [DecidableEq E]
    {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    {y : Bool ⊕ E → v297605} {j h : ℝ} (hj : 0 ≤ j) (hy : 0 < Flat.w844658 y)
    (w125360 : w739545 T y (C.F.val (w156992 T y) - 1) (w539481 T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (w156992 T y) - w816101 C.F.tov412880 ℓ (Flat.w844658 y) T y) ≤ h + j :=
  w551661 C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    (fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩) one_pos hj le_rfl hy w125360
    (fun a => hh a _ fun _ hx => (mem_filter.1 hx).2) S hS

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
  obtain ⟨K, hK0, hK⟩ := w495522 hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r₀, i₀, ho, hb⟩ := w324015 hn h
  have w908846 (r : ρ) : ∑ i, w802733 r₀ i₀ r i = w110606 τ r :=
    (w014287 r₀ i₀ r).trans (congrFun ho.row r)
  refine ⟨w802733 r₀ i₀, fun r i w573381 => w180699.2 fun k hk hik => ho.ne k (hk ▸ hik ▸ w573381),
    w908846, fun i => (w018008 r₀ i₀ i).trans (congrFun ho.v345744 i), fun S hS => ?_⟩
  obtain ⟨_, hV⟩ := w111061 fun e he => (hs.1 (i₀ ⟨0, hn⟩)).2.2.1 e he
  have w262360 : (0 : ℝ) < L := by linarith
  have w547519 := add_nonneg hD n.cast_nonneg
  have h1 := w825585 C w938671 h (div_nonneg (mul_nonneg hK0 w547519) w262360.le)
    (by linarith [(hV j L w262360.le).1]) (hK j n L D _ τ hL hn hD h hf) hb S hS
  simp only [w426797, w184902, w908846] at h1
  simp only [add_mul, add_div]
  linarith [mul_nonneg hK0 (Real.log_nonneg (by simp : (1 : ℝ) ≤ n + 1)),
    div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ρ * Fintype.card κ) w547519) w262360.le]

end w357961.v174784

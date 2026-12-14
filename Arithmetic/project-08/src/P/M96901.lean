module

public import P.M30288
import P.M13137

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open w585881
variable {F : Flat} {I : Finset w656522} {E : Finset ℝ}

private theorem w928997.w631373 (Φ : w928997 F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) : ∃ sh w, w492976 s.v sh w ∧ w049128 Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.w232864 β) = 0 :=
      tendsto_nhds_unique (Φ.w168369 (w603818 hs β)) (by simp only [w332576, tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in w380103, ∃ x : ℕ × (w992292 E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      v256876 (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ w239070 s.v x.2.1 x.2.2 := by
    filter_upwards [w869590 (w034941 (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := w750490 (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := w070062 ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, w800729, -⟩ := w495577 F hs Φ.Φ Φ.le Φ.q (fun β => Φ.w168369 (w603818 hs β)) hx
  exact ⟨_, w, hw, w800729⟩

private theorem w772941 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : w142571 w656522 → Prop}
    {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hs : s.v225906 Q) (hs' : s'.v225906 Q) : (s.v078602 s').v225906 Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [w911996.v078602, w911996.v108763, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [w911996.v078602, w911996.v108763, hi]⟩

private theorem w937468 {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {sh w} (h : w492976 (s.v078602 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem w928997.w070630 (Φ : w928997 F I E) {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (c : ℝ)
    (hs : s.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E)) :
    Φ.q (s.v078602 s') + Fintype.card ρ * c ≤ Φ.q ((s.w232864 fun i => s.β i + c).v078602 s') := by
  obtain ⟨sh, w, hw, w800729⟩ := Φ.w631373 (w772941 hs hs')
  refine le_of_eq_of_le ?_ (w800729 (Sum.elim (fun i => s.β i + c) s'.β))
  simp [w911996.v078602, w911996.v108763, ← sum_mul, w937468 hw]

theorem w928997.w141163 (Φ : w928997 F I E) : w313198 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.w070630 c hs hs')
  have h := Φ.w070630 (-c) (w603818 hs fun i => s.β i + c) hs'
  have e : ((s.w232864 fun i => s.β i + c).w232864 fun i => (s.w232864 fun i => s.β i + c).β i + -c) = s := by
    simp [w911996.w232864]
  rw [e] at h
  linarith

theorem w928997.w213170 (Φ : w928997 F I E) (Z : w525525 F) : w048028 I E Φ.q (w445076 Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.w168369 hs) ((Z.link s I E hs).mono_left w869590) ?_
  filter_upwards [w869590 (w034941 (I := I))] with p hp
  exact w762575 hs hp.2 _ (Φ.le p)

variable (C : w039973) {ℓ : ℕ} (hℓ : ℓ.Prime)

def w488313 (E : Finset ℝ) (p : ℕ × ℕ) : w315049 (w992292 E) :=
  if h : 0 < Flat.w844658 (w420562 E p.2 p.1) then C.w832446 hℓ _ h else w819932 C.F.tov412880 (w420562 E p.2 p.1)

theorem w506155 (p : ℕ × ℕ) : (w488313 C hℓ E p).G = Flat.w844658 (w420562 E p.2 p.1) := by
  unfold w488313; split_ifs
  · rfl
  · exact C.F.w385255 _

theorem w634355 (p : ℕ × ℕ) (S : Finset (w992292 E)) :
    (w488313 C hℓ E p).g S = C.F.g fun v : S => w420562 E p.2 p.1 v := by
  unfold w488313; split_ifs <;> rfl

theorem w105240 (p : ℕ × ℕ) {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (w488313 C hℓ E p).val T ≤ C.F.val (w156992 T (w420562 E p.2 p.1)) := by
  unfold w488313; split_ifs with h
  · exact w796168 hℓ (C.F.w385255 _).le h (w050328 C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem w097445 (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.w844658 (w420562 E j L) := by
  have h1 : F.g ![(0 : v297605), !₂[0, L]] ≤ F.g (w420562 E j L) := F.w665324 <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : v297605) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.w749239 _ _ ▸ h2).trans_le (h1.trans_eq (F.w385255 _))

private theorem w995066 (p : ℕ × ℕ) (hp : 0 < p.1) {X : w992292 E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (w488313 C hℓ E p).val T =
      w816101 C.F.tov412880 ℓ (Flat.w844658 (w420562 E p.2 p.1)) T (w420562 E p.2 p.1) := by
  rw [w488313, dite_eq_left (w097445 C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem w599033 (p : ℕ × ℕ) (hp : 0 < p.1) {X : w992292 E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (w488313 C hℓ E p).val ((ℓ : ℚ) • T) = (w488313 C hℓ E p).val T - 1 := by
  have h := w097445 (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [w995066 C hℓ p hp, w995066 C hℓ p hp]
  exact w365585 hℓ (C.F.w385255 _).le h (w050328 C hℓ _ le_rfl h) h0

private theorem w863945 (Z : w525525 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → w315049 (w992292 E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = w488313 C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in w652370, ∃ x : ℕ × (w992292 E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (v256876 (w819932 C.F.tov412880 (w420562 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ w239070 s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (w926334 (w819932 C.F.tov412880 (w420562 E p.2 p.1)) s I p.2 p.1 -
          w926334 (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (w082968 s.v (w236555 x.2.2 x.1) - w046113 (w236555 x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := w417961 C hs (1 - w445076 Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [w034941 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ w800715
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, w995066 C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem w901995 (Z : w525525 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 w656522 ρ κ)
    (hs : s.v225906 (v349236 I E)) : ∃ K : ℝ, ∀ᶠ p in w652370, |w926334 (w488313 C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [w332576]⟩
  obtain ⟨K, hK⟩ := w863945 C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => w488313 C hℓ E)
    fun w336998 h => by obtain rfl := mem_singleton.1 h; rfl
  have w463900 : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|w445076 Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, w034941 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ w800715 w974735
  have h1 := w762575 (ψ := w819932 C.F.tov412880 (w420562 E p.2 p.1)) hs hj p.1 (w105240 C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.w900024 ht.pos ht.ne).w949211 (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' w463900).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (w445076 Z.F s),
      neg_abs_le (w445076 Z.F s)]

def w765970 (Z : w525525 C.F) (I : Finset w656522) (E : Finset ℝ) : w928997 C.F I E where
  Φ := w488313 C hℓ E
  w528688 p _ := w506155 C hℓ p
  w254167 := w634355 C hℓ
  le := w105240 C hℓ
  bdd := w901995 C hℓ Z

open Classical in
def w138705 (Z : w525525 C.F) (I : Finset w656522) (E : Finset ℝ) (ℓ : ℕ) : w473935 w656522 :=
  if h : ℓ.Prime then (w765970 C h Z I E).q else fun _ => 0

theorem w598168 (Z : w525525 C.F) : @w138705 C Z I E ℓ = @w928997.q _ _ _ (w765970 C hℓ Z I E) := by
  funext ρ κ s
  simp only [w138705, hℓ, dite_true]

theorem w017852 (Z : w525525 C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    w679511 I E (w445076 Z.F) P (w138705 C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → w315049 (w992292 E) := fun ℓ p =>
    if h : ℓ.Prime then w488313 C h E p else w819932 C.F.tov412880 (w420562 E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = w488313 C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have w513829 (β : κ → ℝ) := (Z.link _ I E (w603818 hs β)).mono_left w869590
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (w926334 (w819932 C.F.tov412880 (w420562 E p.2 p.1)) s I p.2 p.1 - w926334 (ψ ℓ p) s I p.2 p.1)) w380103
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (w445076 Z.F s - w138705 C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((w513829 s.β).sub ?_).const_mul _
    rw [hψ ℓ h, w598168 C (hP ℓ h)]
    exact (w765970 C (hP ℓ h) Z I E).w168369 hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : w445076 Z.F (s.w232864 β) = 0 :=
      tendsto_nhds_unique (w513829 β) (by simp only [w332576, tendsto_const_nhds])
    have hs0 : w445076 Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [w332576])]
    simpa [w082968] using hε.le
  obtain ⟨K, hK⟩ := w863945 C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono w869590).choice
  obtain ⟨w, hw, w800729, w128125⟩ := w495577 C.F hs (fun p => w819932 C.F.tov412880 (w420562 E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (w445076 Z.F) w513829 (hx.mono fun _ h => h.1)
  refine ⟨_, w, w800729, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (w128125.add (w399703 K)) (hx.mono fun _ h => h.2)
  linarith

end w357961.v174784

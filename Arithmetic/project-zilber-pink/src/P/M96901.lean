module

public import P.M30288
import P.M13137

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open w585881
variable {F : Flat} {I : Finset w656522} {E : Finset ℝ}

private theorem w299618 {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {l : Filter (ℕ × ℕ)}
    [l.NeBot] {φ : ℕ × ℕ → w315049 (w992292 E)} {s : w911996 w656522 ρ κ} {a : ℝ}
    (h : Tendsto (fun p => w926334 (φ p) s I p.2 p.1) l (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique h (by simp only [w332576]; exact tendsto_const_nhds)

private theorem w267815 {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : w911996 w656522 ρ κ}
    {J : w473935 w656522} (w513829 : ∀ β, J (s.w232864 β) = J s) : w492976 s.v 0 0 ∧ w049128 J s 0 :=
  ⟨⟨fun _ _ => le_rfl, fun _ _ _ => rfl, isEmptyElim, fun _ => by simp⟩, fun β => by simp [w513829]⟩

private theorem w928997.w631373 (Φ : w928997 F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) :
    ∃ sh w, w492976 s.v sh w ∧ w049128 Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, 0, w267815 fun β =>
      (w299618 (Φ.w168369 (w603818 hs β))).trans (w299618 (Φ.w168369 hs)).symm⟩
  have h : ∀ᶠ p in w652370, ∃ x : ℕ × _ × _,
      v256876 (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ w239070 s.v x.2.1 x.2.2 :=
    (w034941 (I := I)).mono fun p hp => by
      obtain ⟨n, τ, h1, -⟩ := w750490 (Φ.Φ p) hs hp.2 (L := p.1) (by linarith [hp.1]) 0
      obtain ⟨π, h2⟩ := w070062 h1.ne
      exact ⟨(n, τ, π), h1, h2⟩
  obtain ⟨f, hf⟩ := h.choice
  obtain ⟨w, hw, w800729, -⟩ := w495577 (π := fun p => (f p).2.2) F hs Φ.Φ
    Φ.le Φ.q (fun β => Φ.w168369 (w603818 hs β))
    (hf.filter_mono w869590)
  exact ⟨_, w, hw, w800729⟩

private theorem w772941 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ']
    {Q : w142571 w656522 → Prop} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hs : s.v225906 Q)
    (hs' : s'.v225906 Q) : (s.v078602 s').v225906 Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i <;> simp [w911996.v078602, w911996.v108763, hs.1 _, hs'.1 _]
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := hs.2 j
      exact ⟨.inl i, fun j' => by cases j' <;> simp [w911996.v078602, w911996.v108763, hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 j
      exact ⟨.inr i, fun j' => by cases j' <;> simp [w911996.v078602, w911996.v108763, hi]⟩

private theorem w937468 {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {sh w} (h : w492976 (s.v078602 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ (by simp [w911996.v078602, w911996.v108763])
  have h2 : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ (by simp [w911996.v078602, w911996.v108763])
  simp_rw [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  have h3 := fun j => h.row (.inl j)
  simp only [Fintype.sum_sum_type, h2, sum_const_zero, add_zero] at h3
  simp [h3]

private theorem w928997.w070630 (Φ : w928997 F I E) {ρ κ ρ' κ' : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : w911996 w656522 ρ κ}
    {s' : w911996 w656522 ρ' κ'} (c : ℝ) (hs : s.v225906 (v349236 I E)) (hs' : s'.v225906 (v349236 I E)) :
    Φ.q (s.v078602 s') + Fintype.card ρ * c ≤ Φ.q ((s.w232864 fun i => s.β i + c).v078602 s') := by
  obtain ⟨sh, w, hw, w800729⟩ := Φ.w631373 (w772941 hs hs')
  have h : ∑ i, sh i * (Sum.elim (fun i => s.β i + c) s'.β i - (s.v078602 s').β i) =
      Fintype.card ρ * c := by
    rw [Fintype.sum_sum_type, ← w937468 hw, sum_mul]
    simp [w911996.v078602, w911996.v108763]
  rw [← h]
  exact w800729 _

theorem w928997.w141163 (Φ : w928997 F I E) : w313198 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ ⟨v, x, β⟩ s' c hs hs'
  have h := Φ.w070630 (s := ⟨v, x, fun i => β i + c⟩) (-c) hs hs'
  have := Φ.w070630 c hs hs'
  simp only [w911996.w232864, add_neg_cancel_right] at h this ⊢
  linarith

theorem w928997.w213170 (Φ : w928997 F I E) (Z : w525525 F) : w048028 I E Φ.q (w445076 Z.F) := by
  intro ρ κ _ _ _ s hs
  exact le_of_tendsto_of_tendsto (Φ.w168369 hs) ((Z.link s I E hs).mono_left w869590)
    (((w034941 (I := I)).filter_mono w869590).mono fun p hp =>
      w762575 hs hp.2 _ (Φ.le p))

variable (C : w039973) {ℓ : ℕ} (hℓ : ℓ.Prime)

def w488313 (E : Finset ℝ) (p : ℕ × ℕ) : w315049 (w992292 E) :=
  if h : 0 < Flat.w844658 (w420562 E p.2 p.1) then C.w832446 hℓ _ h
  else w819932 C.F.tov412880 (w420562 E p.2 p.1)

theorem w506155 (p : ℕ × ℕ) : (w488313 C hℓ E p).G = Flat.w844658 (w420562 E p.2 p.1) := by
  unfold w488313
  split_ifs
  · rfl
  · exact C.F.w385255 _

theorem w634355 (p : ℕ × ℕ) (S : Finset (w992292 E)) :
    (w488313 C hℓ E p).g S = C.F.g fun v : S => w420562 E p.2 p.1 v := by
  unfold w488313
  split_ifs <;> rfl

theorem w105240 (p : ℕ × ℕ) {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (w488313 C hℓ E p).val T ≤ C.F.val (w156992 T (w420562 E p.2 p.1)) := by
  unfold w488313
  split_ifs with h
  · exact w796168 hℓ (C.F.w385255 _).le h (w050328 C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem w097445 (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < Flat.w844658 (w420562 E j L) := by
  rw [← F.w385255]
  refine lt_of_lt_of_le ?_
    (F.w665324 (y := ![0, !₂[0, L]]) ?_)
  · change 0 < F.tov412880.d _ _
    rw [F.w749239]
    simp [w420562, EuclideanSpace.dist_eq, abs_of_pos hL, hL]
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, by simp [w420562]⟩, ⟨.inl true, by simp [w420562]⟩]

theorem w599033 (p : ℕ × ℕ) (hp : 0 < p.1) {X : w992292 E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (w488313 C hℓ E p).val ((ℓ : ℚ) • T) = (w488313 C hℓ E p).val T - 1 := by
  have h := w097445 (E := E) C.F p.2 (Nat.cast_pos.2 hp)
  rw [w488313, dif_pos h]
  exact w365585 hℓ (C.F.w385255 _).le h (w050328 C hℓ _ le_rfl h) h0

private theorem w863945 (Z : w525525 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [Nonempty ρ] {s : w911996 w656522 ρ κ} (hs : s.v225906 (v349236 I E)) {P : Finset ℕ}
    (hP : ∀ ℓ ∈ P, ℓ.Prime) (ψ : ℕ → ℕ × ℕ → w315049 (w992292 E))
    (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = w488313 C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in w652370, ∃ x : ℕ × _ × _,
      (v256876 (w819932 C.F.tov412880 (w420562 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧
        w239070 s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (w926334 (w819932 C.F.tov412880 (w420562 E p.2 p.1)) s I p.2 p.1 -
          w926334 (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (w082968 s.v (w236555 x.2.2 x.1) - w046113 (w236555 x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := w417961 C hs (1 - w445076 Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [w034941 (I := I),
    (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))] with p hp hlt
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 ((neg_sub _ _).le.trans hlt.le)
  refine ⟨(n, τ, π), ⟨h1, h2⟩, h3 P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  show (ψ ℓ p).val T = _
  rw [hψ ℓ hℓ, w488313, dif_pos (w097445 C.F _ (L := p.1) (by linarith [hp.1]))]
  rfl

theorem w901995 (Z : w525525 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : w911996 w656522 ρ κ) (hs : s.v225906 (v349236 I E)) :
    ∃ K : ℝ, ∀ᶠ p in w652370, |w926334 (w488313 C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, Eventually.of_forall fun p => by simp [w332576]⟩
  obtain ⟨K, hK⟩ := w863945 C Z hs (P := {ℓ}) (fun _ h => mem_singleton.1 h ▸ hℓ)
    (fun _ => w488313 C hℓ E) fun _ h => by obtain rfl := mem_singleton.1 h; rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ π (a : ℝ), w183432 s.v π →
      Real.log ℓ * a ≤ Fintype.card ρ * (w082968 s.v π - w046113 π) + 1 → a ≤ M :=
    ⟨_, fun π a hπ h => (le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))).2
      (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hπ.w949211 (Nat.cast_nonneg _)) 1))⟩
  refine ⟨|w445076 Z.F s| + 1 + |M|, ?_⟩
  filter_upwards [hK, w034941 (I := I),
    (Tendsto.div_atTop (a := K) tendsto_const_nhds w657560).eventually (gt_mem_nhds one_pos),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
    with p ⟨x, ⟨h1, h2⟩, h3⟩ hp hK1 ⟨hd, hu⟩
  simp only [sum_singleton] at h3
  have h4 := hM _ _ (h2.w900024 h1.pos h1.ne) (h3.trans (by linarith))
  have := w762575 (φ := w488313 C hℓ E p) (ψ := w819932 C.F.tov412880 (w420562 E p.2 p.1))
    hs hp.2 p.1 (w105240 C hℓ p)
  exact abs_le.2 ⟨by linarith [le_abs_self M, neg_abs_le (w445076 Z.F s)],
    by linarith [le_abs_self (w445076 Z.F s), abs_nonneg M]⟩

def w765970 (Z : w525525 C.F) (I : Finset w656522) (E : Finset ℝ) : w928997 C.F I E where
  Φ := w488313 C hℓ E
  w528688 p _ := w506155 C hℓ p
  w254167 := w634355 C hℓ
  le := w105240 C hℓ
  bdd := w901995 C hℓ Z

open Classical in
def w138705 (Z : w525525 C.F) (I : Finset w656522) (E : Finset ℝ) (ℓ : ℕ) : w473935 w656522 :=
  if h : ℓ.Prime then (w765970 C h Z I E).q else fun _ => 0

theorem w598168 (Z : w525525 C.F) :
    @w138705 C Z I E ℓ = @w928997.q _ _ _ (w765970 C hℓ Z I E) := by
  delta w138705
  simp [hℓ]

theorem w017852 (Z : w525525 C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    w679511 I E (w445076 Z.F) P (w138705 C Z I E) := by
  intro ρ κ _ _ _ s hs ε hε
  beta_reduce
  let ψ := fun ℓ => if h : Nat.Prime ℓ then w488313 C h E else w488313 C Nat.prime_two E
  have hq : ∀ ℓ ∈ P, Tendsto (fun p => w926334 (ψ ℓ p) s I p.2 p.1) w380103
      (𝓝 (w138705 C Z I E ℓ s)) := fun ℓ h => by
    rw [w598168 C (hP ℓ h)]
    simpa [ψ, dif_pos (hP ℓ h), w765970] using (w765970 C (hP ℓ h) Z I E).w168369 hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 := w299618 (Z.link s I E hs)
    obtain ⟨h1, h2⟩ := w267815 (s := s) (J := w445076 Z.F) fun β =>
      (w299618 (Z.link _ I E (w603818 hs β))).trans h0.symm
    refine ⟨0, 0, h2, h1, ?_⟩
    refine (sum_eq_zero fun ℓ h => ?_).trans_le (by simp [w082968, hε.le])
    simp [w299618 (hq ℓ h), h0]
  obtain ⟨K, hK⟩ := w863945 C Z hs hP ψ fun ℓ h => dif_pos (hP ℓ h)
  obtain ⟨f, hf⟩ := hK.choice
  obtain ⟨w, hw, w800729, hc⟩ := w495577 (π := fun p => (f p).2.2) C.F hs
    (fun p => w819932 C.F.tov412880 (w420562 E p.2 p.1)) (fun _ _ _ _ _ _ => le_rfl) (w445076 Z.F)
    (fun β => (Z.link _ I E (w603818 hs β)).mono_left w869590)
    ((hf.filter_mono w869590).mono fun _ h => h.1)
  refine ⟨_, w, w800729, hw, ?_⟩
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum P fun ℓ h =>
    (((Z.link s I E hs).mono_left w869590).sub (hq ℓ h)).const_mul (Real.log ℓ))
    (hc.add (w399703 K)) ((hf.filter_mono w869590).mono fun _ h => h.2)
  linarith

end w357961.v174784

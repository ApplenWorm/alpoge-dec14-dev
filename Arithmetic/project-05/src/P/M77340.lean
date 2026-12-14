module

public import P.M05191
import P.M41162
import P.M67288
import P.M37618

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def w349048 (y : V → v297605) : Set v297605 := convexHull ℝ (Set.range y)

def w186413 (y : V → v297605) (v : V) : w349048 y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def w485098 (R : Set v297605) (K : B → Set v297605) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def w668408 (F : Flat) {R : Set v297605} {G : ℝ} (K : B → Set v297605) (ψ : w838692 R B G) : Prop :=
  ψ.w024565 F.tov412880 Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : v297605) ∈ K b) → ψ.I b pos ≤ w772680 (K b)

def w389865 (F : Flat) (T : w889322 B Z W V X) (y : V → v297605) (K : B → Set v297605) : ℝ :=
  sInf {r | ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), w668408 F K ψ ∧ r = ψ.val T (w186413 y)}

variable (F : Flat) {T : w889322 B Z W V X} {y : V → v297605}

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
private theorem w720430 {R : Set v297605} (node : A → B) (pos : A → R) (b : B) :
    Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) = v746049 node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm

theorem w712962 {R : Set v297605} {G : ℝ} (hG : 0 < G) {ψ : w838692 R B G} (h : ψ.w024565 F.tov412880 Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ w772680 (v746049 node (Subtype.val ∘ pos) b)) :
    w668408 F (fun b => convexHull ℝ (v746049 node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have w713276 : Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin : (v746049 node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have w150264 := w136327.w533496 hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [w720430] at w150264
  linarith [hI b]

theorem w668408.w411369 {R : Set v297605} {G : ℝ} (hG : 0 < G) {K : B → Set v297605} {ψ : w838692 R B G} (h : w668408 F K ψ)
    (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R) (hp : ∀ a, (pos a : v297605) ∈ K (node a)) :
    w952187 F.tov412880 T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b => w772680 (K b) := by
  intro M _ w801339 u θ w713276
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.w178956 _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.w818447 hG h0 y node pos w801339 (w136327.w098546 w713276)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)

private theorem w668408.mono {R : Set v297605} {G : ℝ} (hG : 0 < G) {K K' : B → Set v297605} {ψ : w838692 R B G} (h : w668408 F K ψ)
    (hK : w485098 R K) (hK' : w485098 R K') (w854993 : ∀ b, K b ⊆ K' b) : w668408 F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := w940279 (hK b).2.1.isBounded (hK b).1 hε
  have w713276 : Nonempty S := hS.coe_sort
  let pos' : S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have w150264 := w136327.w533496 hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => w854993 b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at w150264
  linarith [h.2 b S pos' fun p => hSK p.2]

private theorem w656921 {R : Set v297605} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ) (Ψ : ℕ → w838692 R B G)
    (hΨ : ∀ i, (Ψ i).w024565 F.tov412880 Subtype.val id) {K : B → Set v297605}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : v297605) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ w772680 (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : w838692 R B G, w668408 F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := w838692.w645728 hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)

private theorem w004899 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)

theorem w901737 {K : B → Set v297605} {ψ : w838692 (w349048 y) B (Flat.w844658 y)} (h : w668408 F K ψ) :
    w389865 F T y K ≤ ψ.val T (w186413 y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.v479103 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem w805551 [Nonempty V] : w485098 (w349048 y) fun _ : B => w349048 y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem w136048 (hy : 0 < Flat.w844658 y) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, w848425] at hy
  exact lt_irrefl _ hy

omit [DecidableEq V] in
private theorem w530790 (pos : A → w349048 y) : F.g (Subtype.val ∘ pos) ≤ Flat.w844658 y := by
  rw [w136327.w515297, ← w661398]
  exact w451163 _ _ fun a => (pos a).2

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.w844658 y)
include h0 hy

private theorem w408546 (node : A → B) (pos : A → w349048 y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, w952187 F.tov412880 (T.w857491 n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), ψ.w024565 F.tov412880 Subtype.val id ∧ ψ.val T (w186413 y) ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  have := w136048 hy
  w421789 F.tov412880 Subtype.val hy (fun _ _ _ => w530790 F) h0 (w186413 y) node pos s r h

private theorem w234287 {K : B → Set v297605} (hK : w485098 (w349048 y) K) :
    ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), w668408 F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos : B → w349048 y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := w136327.w596258 F.tov412880 T y c
  obtain ⟨ψ, hψ, -, hI⟩ := w408546 F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have w713276 : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have w150264 := w136327.w533496 hy hψ b (hK b).2.1.isBounded pos' hp (fun a : {a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := w849396 (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => pos a)).isBounded
  have hI0 : ψ.I b (fun a : {a // id a = b} => pos a) ≤ 0 := hI b
  linarith

theorem v413367 {K : B → Set v297605} (hK : w485098 (w349048 y) K) :
    ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), w668408 F K ψ ∧ ψ.val T (w186413 y) = w389865 F T y K := by
  obtain ⟨w652736, w807459⟩ := w234287 F h0 hy hK
  have hseq : ∀ i : ℕ, ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), w668408 F K ψ ∧
      ψ.val T (w186413 y) < w389865 F T y K + 1 / ((i : ℝ) + 1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y),
      w668408 F K ψ ∧ r = ψ.val T (w186413 y)}) ⟨_, w652736, w807459, rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ w107972 using hseq
  obtain ⟨ψ, hψ, hle⟩ := w656921 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (w186413 y)
    (s := w389865 F T y K) fun ε hε => (w004899 hε).mono fun i hi => by linarith [w107972 i]
  exact ⟨ψ, hψ, hle.antisymm (w901737 F hψ)⟩

theorem w324689 {K K' : B → Set v297605} (hK : w485098 (w349048 y) K) (hK' : w485098 (w349048 y) K')
    (h : ∀ b, K b ⊆ K' b) : w389865 F T y K' ≤ w389865 F T y K := by
  obtain ⟨ψ, hψ, w107972⟩ := v413367 F h0 hy hK
  exact w107972 ▸ w901737 F (hψ.mono F hy hK hK' h)

theorem w495143 {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.w857491 ν).v038025 u θ ≠ 0 ∧
    ν * (w389865 F T y (fun _ => w349048 y) - ε) ≤ F.val (w156992 ((T.w857491 ν).v038025 u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := w136048 hy
  have w264725 := w136327.w416532 F.tov412880 y fun ν hν u θ hθ w713276 => (hcon ν hν u θ hθ w713276).le
  let pos : B × V → w349048 y := fun a => w186413 y a.2
  obtain ⟨ψ, hψ, w107972, hI⟩ := w408546 F h0 hy Prod.fst pos fun n =>
    w136327.w882349 F.tov412880 y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (w186413 y) pos ▸ w530790 F (Sum.elim (w186413 y) pos)) (w264725 n)
  have w817660 : ∀ b, v746049 Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := w712962 F hy hψ Prod.fst_surjective pos fun b => by
    rw [w817660, ← w661398]
    exact hI b
  simp only [w817660] at hadm
  have hle : w389865 F T y (fun _ => w349048 y) ≤ ψ.val T (w186413 y) := w901737 F hadm
  linarith

private theorem w659214 {L : B → Set v297605} (hL : w485098 (w349048 y) L) (w881715 : ℕ → B → Set v297605)
    (hKs : ∀ i, w485098 (w349048 y) (w881715 i)) (hsub : ∀ i b, w881715 i b ⊆ L b) {s m : ℝ}
    (hs : ∀ i : ℕ, w389865 F T y (w881715 i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, w772680 (w881715 i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, w485098 (w349048 y) K ∧ (∀ b, K b ⊆ L b) ∧ w389865 F T y K ≤ s ∧ ∑ b, w772680 (K b) ≤ m := by
  choose K hK w752278 using fun b => w136327.w017784 (hyperfilter ℕ) (hL b).2.1 (fun i => w881715 i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ w107972 using fun i => v413367 F h0 hy (hKs i)
    refine (w656921 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (w186413 y) (s := s) fun ε hε => (w004899 hε).mono fun i hi => by
        linarith [w107972 i, hs i]).elim fun ψ hψ => (w901737 F hψ.1).trans hψ.2
    have hc : 0 < Real.pi + Fintype.card A := by positivity
    filter_upwards [w752278 b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := w136327.w824565 hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := w268418 (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 1 + Fintype.card B * Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, w456160⟩ := ((w004899 hδ).and (eventually_all.2 fun b => w752278 b _ hδ)).exists
    have h1 := sum_le_sum fun b (_ : b ∈ univ) => w268418 (hKs i b).2.1.isBounded hδ.le (w456160 b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]

private theorem w324162 : ∃ K : B → Set v297605, w485098 (w349048 y) K ∧
    w389865 F T y K ≤ w389865 F T y (fun _ => w349048 y) ∧ ∀ K' : B → Set v297605, w485098 (w349048 y) K' →
      w389865 F T y K' ≤ w389865 F T y (fun _ => w349048 y) → ∑ b, w772680 (K b) ≤ ∑ b, w772680 (K' b) := by
  have hV := w136048 hy
  let D : Set ℝ := {r | ∃ K : B → Set v297605, w485098 (w349048 y) K ∧
    w389865 F T y K ≤ w389865 F T y (fun _ => w349048 y) ∧ r = ∑ b, w772680 (K b)}
  have w713276 : D.Nonempty := ⟨_, _, w805551, le_rfl, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => w849396 (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i : ℕ => exists_lt_of_csInf_lt w713276
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose w881715 hKs hΦ hsum using hr
  obtain ⟨K, hK, -, w589761, hKV⟩ := w659214 F h0 hy w805551 w881715 hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, w589761, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩

theorem w810324 : ∃ K : B → Set v297605, w485098 (w349048 y) K ∧
    w389865 F T y K = w389865 F T y (fun _ => w349048 y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set v297605,
      w485098 (w349048 y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (w772680 (K b) - w772680 (K' b)) →
      w389865 F T y K + θ ≤ w389865 F T y K' := by
  have hV := w136048 hy
  obtain ⟨K, hK, hΦ, w464930⟩ := w324162 F h0 hy
  refine ⟨K, hK, hΦ.antisymm (w324689 F h0 hy hK w805551 fun b => (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose w881715 hKs hsub w799057 hlt using fun i : ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, w763155, hV'⟩ := w659214 F h0 hy hK w881715 hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, w772680 (K b) - δ) fun i => by
      have h := w799057 i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [w464930 K' hK' (w763155.trans hΦ)]

private theorem w423499 {K P : B → Set v297605} (hK : w485098 (w349048 y) K) {c : B → v297605} (hc : ∀ b, c b ∈ K b)
    {C τ η : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      w952187 F.tov412880 (T.w857491 n) y node (c ∘ node) (n * C) 0) (w551961 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, w136327.v092244 (c b) τ '' K b ⊆ P b) :
    ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), ψ.w024565 F.tov412880 Subtype.val id ∧
      ψ.val T (w186413 y) ≤ (1 - τ) * w389865 F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → w349048 y), (∀ a, (pos a : v297605) ∈ P b) →
        ψ.I b pos ≤ w772680 (P b) + η := by
  classical
  obtain ⟨w652736, w807459, w107972⟩ := v413367 F h0 hy hK
  choose S hS hSK hV using fun b => w940279 (hK b).2.1.isBounded (hK b).1 hη
  have hmem : ∀ a : Σ b, S b, (a.2 : v297605) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let w838366 : (Σ b, S b) → w349048 y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁ : (Σ b, S b) → w349048 y := fun a => ⟨w136327.v092244 (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) w551961 (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := w408546 F h0 hy Sigma.fst pos₁ (s := (1 - τ) * w389865 F T y K + τ * C)
    (r := fun b => (1 - τ) * w772680 (K b)) fun n => by
      have h := w136327.w069489 (w807459.w411369 F hy (w136327.w825182 h0 n) (w186413 y) Sigma.fst w838366 hmem)
        (hC _ Sigma.fst n) w551961 hτ1
      rw [w652736.pow, w107972, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have w713276 : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange : Set.range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => pos₁ a) =
      w136327.v092244 (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have w150264 := w136327.w533496 hy hψ b (hP b) pos hp (fun a : {a : Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, w136327.w431328 (S b).finite_toSet.isBounded (hS b) _ hτ1] at w150264
  nlinarith [hI b, hV b, mul_nonneg w551961 hη.le]

private theorem w060018 {K P : B → Set v297605} (hK : w485098 (w349048 y) K) {c : B → v297605} (hc : ∀ b, c b ∈ K b)
    {C τ : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      w952187 F.tov412880 (T.w857491 n) y node (c ∘ node) (n * C) 0) (w551961 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, w136327.v092244 (c b) τ '' K b ⊆ P b) :
    w389865 F T y P ≤ (1 - τ) * w389865 F T y K + τ * C := by
  choose Ψ hΨ w107972 hI using fun i : ℕ =>
    w423499 F h0 hy hK hc hC w551961 hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := w656921 F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (w004899 hε).mono fun i hi => by linarith [hI i b A pos hp])
    (w186413 y) fun ε hε => Eventually.of_forall fun i => (w107972 i).trans (le_add_of_nonneg_right hε.le)
  exact (w901737 F hψ).trans hle

theorem w909430 {K : B → Set v297605} (hK : w485098 (w349048 y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset v297605, (∀ b, (S b).Nonempty ∧ (S b : Set v297605) ⊆ K b) ∧
      w389865 F T y (fun b => convexHull ℝ (S b : Set v297605)) ≤ w389865 F T y K + ε := by
  choose c hc w724196 using fun b => w136327.w214105 (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, w819175, hC⟩ := w136327.w596258 F.tov412880 T y c
  have w186227 : 0 < C + ε := by positivity
  have w551961 : 0 < ε / (C + ε) := div_pos hε w186227
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one w186227).2 (le_add_of_nonneg_left w819175)
  choose S hS hSK w825365 using fun b => w724196 b _ w551961 hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (w060018 F h0 hy hK hc hC w551961.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) w825365).trans ?_⟩
  obtain ⟨ψ, -, w107972⟩ := v413367 F h0 hy hK
  have hΦ : 0 ≤ w389865 F T y K := w107972 ▸ ψ.v479103 _ _
  have w533035 := div_mul_cancel₀ ε w186227.ne'
  nlinarith [mul_nonneg w551961.le hΦ, mul_pos w551961 hε]
end

end w357961.v174784

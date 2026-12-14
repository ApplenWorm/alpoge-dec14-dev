module

public import P.M05191
import P.M41162
import P.M67288
import P.M37618

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def w349048 (y : V → v297605) : Set v297605 := convexHull ℝ (Set.range y)

def w186413 (y : V → v297605) (v : V) : w349048 y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def w485098 (R : Set v297605) (K : B → Set v297605) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def w668408 (F : Flat) {R : Set v297605} {G : ℝ} (K : B → Set v297605) (ψ : w838692 R B G) : Prop :=
  ψ.w024565 F.tov412880 Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : v297605) ∈ K b) →
      ψ.I b pos ≤ w772680 (K b)

def w389865 (F : Flat) (T : w889322 B Z W V X) (y : V → v297605) (K : B → Set v297605) : ℝ :=
  sInf {r | ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), w668408 F K ψ ∧ r = ψ.val T (w186413 y)}

variable (F : Flat) {T : w889322 B Z W V X} {y : V → v297605}

theorem w712962 {R : Set v297605} {G : ℝ} (hG : 0 < G) {ψ : w838692 R B G}
    (h : ψ.w024565 F.tov412880 Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ w772680 (v746049 node (Subtype.val ∘ pos) b)) :
    w668408 F (fun b => convexHull ℝ (v746049 node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, ?_⟩
  intro b A' _ _ q hq
  obtain ⟨a₀, ha₀⟩ := hn b
  have : Nonempty {a // node a = b} := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (v746049 node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h1 := w136327.w533496 hG h b (hfin.isCompact_convexHull ℝ).isBounded q hq
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
  have e : Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) =
      v746049 node (Subtype.val ∘ pos) b := by
    rw [v746049, Set.image_eq_range]; rfl
  rw [e, w307519 hfin.isBounded] at h1
  rw [w307519 hfin.isBounded]
  linarith [hI b]

theorem w668408.w411369 {R : Set v297605} {G : ℝ} (hG : 0 < G) {K : B → Set v297605} {ψ : w838692 R B G}
    (h : w668408 F K ψ) (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R)
    (hp : ∀ a, (pos a : v297605) ∈ K (node a)) :
    w952187 F.tov412880 T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y)
      fun b => w772680 (K b) := by
  intro M _ w801339 u θ w713276
  have e := h.1 ((T.v829320 node w801339).v038025 u θ) (Sum.elim y pos)
  rw [Function.id_comp, Sum.comp_elim] at e
  rw [← e]
  refine (ψ.w178956 _ _ u θ).trans ?_
  rw [ψ.w818447 hG h0 y node pos w801339 fun b => w136327.w098546 w713276 b]
  gcongr with b
  exact h.2 b _ _ fun a => by obtain ⟨a, rfl⟩ := a; exact hp a

private theorem w668408.mono {R : Set v297605} {G : ℝ} (hG : 0 < G) {K K' : B → Set v297605} {ψ : w838692 R B G}
    (h : w668408 F K ψ) (hK : w485098 R K) (hK' : w485098 R K') (w854993 : ∀ b, K b ⊆ K' b) :
    w668408 F K' ψ := by
  refine ⟨h.1, ?_⟩
  intro b A _ _ pos hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, w901280, hSK, hS⟩ := w940279 (hK b).2.1.isBounded (hK b).1 hε
  have : Nonempty S := w901280.to_subtype
  let q : S → R := fun s => ⟨s, (hK b).2.2.2 (hSK s.2)⟩
  have h1 := w136327.w533496 hG h.1 b (hK' b).2.1.isBounded pos hp q
    fun s => w854993 b (hSK s.2)
  have h2 := h.2 b S q fun s => hSK s.2
  have e : Set.range (Subtype.val ∘ q) = (S : Set v297605) := by ext p; simp [q]
  rw [e] at h1
  linarith

private theorem w656921 {R : Set v297605} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ)
    (Ψ : ℕ → w838692 R B G) (hΨ : ∀ i, (Ψ i).w024565 F.tov412880 Subtype.val id) {K : B → Set v297605}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R),
      (∀ a, (pos a : v297605) ∈ K b) → ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ w772680 (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : w838692 R B G, w668408 F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hlim⟩ := w838692.w645728 hG 𝒰 Ψ
  refine ⟨ψ, ⟨?_, ?_⟩, le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hlim T y) (hs ε hε)⟩
  · intro V' X' _ _ _ T' y'
    exact tendsto_nhds_unique (hlim _ _) ((tendsto_congr fun i => hΨ i T' y').2 tendsto_const_nhds)
  · intro b A _ _ pos hp
    exact le_of_forall_pos_le_add fun ε hε =>
      le_of_tendsto ((hlim _ pos).div_const _) (hI b A pos hp ε hε)

private theorem w004899 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  Nat.hyperfilter_le_atTop
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_le_nhds hε))

theorem w901737 {K : B → Set v297605} {ψ : w838692 (w349048 y) B (Flat.w844658 y)} (h : w668408 F K ψ) :
    w389865 F T y K ≤ ψ.val T (w186413 y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.v479103 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem w805551 [Nonempty V] : w485098 (w349048 y) fun _ : B => w349048 y :=
  fun _ => ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _),
    (Set.finite_range y).isCompact_convexHull ℝ, convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem w136048 (hy : 0 < Flat.w844658 y) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim y fun _ => 0, w848425] at hy
    exact absurd hy (lt_irrefl 0)
  · exact hV

omit [DecidableEq V] in
private theorem w530790 (pos : A → w349048 y) : F.g (Subtype.val ∘ pos) ≤ Flat.w844658 y := by
  rw [w136327.w515297, w661398, ← w307519 (Set.finite_range y).isBounded]
  exact w217900 (Set.range_subset_iff.2 fun a => (pos a).2)
    ((Set.finite_range y).isCompact_convexHull ℝ).isBounded

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.w844658 y)
include h0 hy

private theorem w408546 (node : A → B) (pos : A → w349048 y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, w952187 F.tov412880 (T.w857491 n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), ψ.w024565 F.tov412880 Subtype.val id ∧
      ψ.val T (w186413 y) ≤ s ∧ ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have := w136048 hy
  exact w421789 F.tov412880 Subtype.val hy (by intro V' _ _ p; exact w530790 F p) h0
    (w186413 y) node pos s r h

private theorem w234287 {K : B → Set v297605} (hK : w485098 (w349048 y) K) :
    ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), w668408 F K ψ := by
  choose c hc using fun b => (hK b).1
  let p : B → w349048 y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := w136327.w596258 F.tov412880 T y c
  obtain ⟨ψ, hψ, -, hI⟩ := w408546 F h0 hy id p (s := C) (r := 0) fun n => hC B id n
  refine ⟨ψ, hψ, ?_⟩
  intro b A _ _ pos hq
  have : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h3 := hI b
  simp only [Pi.zero_apply] at h3
  linarith [w136327.w533496 hy hψ b (hK b).2.1.isBounded pos hq
    (fun a : {a // id a = b} => p a) fun a => by obtain ⟨a, rfl⟩ := a; exact hc a,
    w849396 (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => p a)).isBounded]

theorem v413367 {K : B → Set v297605} (hK : w485098 (w349048 y) K) :
    ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), w668408 F K ψ ∧ ψ.val T (w186413 y) = w389865 F T y K := by
  obtain ⟨w652736, w807459⟩ := w234287 F h0 hy hK
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt
    (s := {r | ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), w668408 F K ψ ∧ r = ψ.val T (w186413 y)})
    ⟨_, w652736, w807459, rfl⟩
    (lt_add_of_pos_right (w389865 F T y K) (Nat.one_div_pos_of_nat (n := i)))
  simp only [Set.mem_setOf_eq] at ht
  choose Ψ hA he using ht
  obtain ⟨ψ, hψ, hle⟩ := w656921 F hy (hyperfilter ℕ) Ψ (fun i => (hA i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      exact .of_forall fun i => ((hA i).2 b A pos hp).trans (le_add_of_nonneg_right hε.le))
    (w186413 y) (s := w389865 F T y K) fun ε hε =>
      (w004899 hε).mono fun i hi => by linarith [hlt i, he i]
  exact ⟨ψ, hψ, le_antisymm hle (w901737 F hψ)⟩

theorem w324689 {K K' : B → Set v297605} (hK : w485098 (w349048 y) K) (hK' : w485098 (w349048 y) K')
    (h : ∀ b, K b ⊆ K' b) : w389865 F T y K' ≤ w389865 F T y K := by
  obtain ⟨ψ, hψ, e⟩ := v413367 F h0 hy hK
  exact (w901737 F (hψ.mono F hy hK hK' h)).trans_eq e

theorem w495143 {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.w857491 ν).v038025 u θ ≠ 0 ∧
    ν * (w389865 F T y (fun _ => w349048 y) - ε) ≤ F.val (w156992 ((T.w857491 ν).v038025 u θ) y) := by
  have := w136048 hy
  by_contra w713276
  push_neg at w713276
  have w817660 : ∀ b, v746049 Prod.fst (Subtype.val ∘ fun p : B × V => w186413 y p.2) b =
      Set.range y := by
    intro b; ext q; simp [v746049, w186413]
  obtain ⟨ψ, hψ, w107972, hI⟩ := w408546 F h0 hy Prod.fst (fun p : B × V => w186413 y p.2)
    (r := fun _ => Flat.w844658 y) fun n => w136327.w882349 F.tov412880 y _ _
      (by
        rw [w136327.w515297, w661398]
        refine w217900 ?_ (Set.finite_range y).isBounded
        rintro _ ⟨v | p, rfl⟩
        exacts [⟨v, rfl⟩, ⟨p.2, rfl⟩])
      (w136327.w416532 F.tov412880 y (fun ν hν u θ hθ hc => (w713276 ν hν u θ hθ hc).le) n)
  have hadm := w712962 F hy hψ Prod.fst_surjective (fun p : B × V => w186413 y p.2)
    fun b => (hI b).trans_eq (by rw [w817660, w661398])
  simp only [w817660] at hadm
  linarith [(w901737 F hadm : w389865 F T y (fun _ => w349048 y) ≤ _)]

private theorem w659214 {L : B → Set v297605} (hL : w485098 (w349048 y) L)
    (w881715 : ℕ → B → Set v297605) (hKs : ∀ i, w485098 (w349048 y) (w881715 i)) (hsub : ∀ i b, w881715 i b ⊆ L b)
    {s m : ℝ} (hs : ∀ i : ℕ, w389865 F T y (w881715 i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, w772680 (w881715 i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, w485098 (w349048 y) K ∧ (∀ b, K b ⊆ L b) ∧ w389865 F T y K ≤ s ∧ ∑ b, w772680 (K b) ≤ m := by
  choose K hK w752278 using fun b => w136327.w017784 (hyperfilter ℕ) (hL b).2.1
    (fun i => w881715 i b) fun i => (hKs i b).imp_right (And.imp_right (And.imp_right fun _ => hsub i b))
  have w264725 := fun δ (hδ : (0 : ℝ) < δ) => Filter.eventually_all.2 fun b => w752278 b δ hδ
  choose w799676 hψs w536362 using fun i => v413367 F h0 hy (hKs i)
  obtain ⟨ψ, hψ, hle⟩ := w656921 F hy (hyperfilter ℕ) w799676 (fun i => (hψs i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      obtain ⟨δ, w522544, w456419⟩ := exists_pos_mul_lt hε (Real.pi + Fintype.card A)
      filter_upwards [w264725 δ w522544] with i hi
      choose q hq w877104 using fun a => (hi b).1 _ (hp a)
      let q' : A → w349048 y := fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩
      have h1 := w136327.w824565 hy (hψs i).1 b pos q' w877104
      have h2 := (hψs i).2 b A q' hq
      linarith [w268418 (hK b).2.1.isBounded w522544.le (hi b).2])
    (w186413 y) (s := s) fun ε hε => (w004899 hε).mono fun i hi => by
      rw [w536362 i]; linarith [hs i]
  refine ⟨K, fun b => (hK b).imp_right (And.imp_right (And.imp_right (·.trans (hL b).2.2.2))),
    fun b => (hK b).2.2.2, (w901737 F hψ).trans hle, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨δ, w522544, e⟩ := exists_pos_mul_lt hε (1 + Fintype.card B * Real.pi)
  obtain ⟨i, hi, hn⟩ := ((w004899 w522544).and (w264725 δ w522544)).exists
  have := sum_le_sum fun b (_ : b ∈ univ) =>
    w268418 (hKs i b).2.1.isBounded w522544.le (hn b).1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  linarith [hm i]

private theorem w324162 : ∃ K : B → Set v297605, w485098 (w349048 y) K ∧
    w389865 F T y K ≤ w389865 F T y (fun _ => w349048 y) ∧ ∀ K' : B → Set v297605, w485098 (w349048 y) K' →
      w389865 F T y K' ≤ w389865 F T y (fun _ => w349048 y) → ∑ b, w772680 (K b) ≤ ∑ b, w772680 (K' b) := by
  have := w136048 hy
  let S := {t | ∃ K' : B → Set v297605, w485098 (w349048 y) K' ∧
    w389865 F T y K' ≤ w389865 F T y (fun _ => w349048 y) ∧ t = ∑ b, w772680 (K' b)}
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨K', hK', -, rfl⟩
    exact sum_nonneg fun b _ => w849396 (hK' b).2.1.isBounded⟩
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt (s := S)
    ⟨_, _, w805551, le_rfl, rfl⟩ (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose w881715 hKs hΦ he using ht
  obtain ⟨K, hK, -, w589761, w691230⟩ := w659214 F h0 hy w805551 w881715 hKs
    (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le))
    fun i => (he i).ge.trans (hlt i).le
  exact ⟨K, hK, w589761, fun K' hK' w763155 => w691230.trans (csInf_le hbdd ⟨K', hK', w763155, rfl⟩)⟩

theorem w810324 : ∃ K : B → Set v297605, w485098 (w349048 y) K ∧
    w389865 F T y K = w389865 F T y (fun _ => w349048 y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set v297605,
      w485098 (w349048 y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (w772680 (K b) - w772680 (K' b)) →
      w389865 F T y K + θ ≤ w389865 F T y K' := by
  have := w136048 hy
  obtain ⟨K, hK, w589761, w464930⟩ := w324162 F h0 hy
  refine ⟨K, hK, le_antisymm w589761 (w324689 F h0 hy hK w805551 fun b => (hK b).2.2.2),
    fun δ hδ => ?_⟩
  by_contra hno
  push_neg at hno
  choose w881715 hKs hsub w006139 hΦs using fun i : ℕ => hno _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K'', w574167, -, w876295, w272399⟩ := w659214 F h0 hy hK w881715 hKs hsub
    (m := ∑ b, w772680 (K b) - δ) (fun i => (hΦs i).le) fun i => by
      have := w006139 i
      rw [sum_sub_distrib] at this
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [w464930 K'' w574167 (w876295.trans w589761)]

private theorem w423499 {K P : B → Set v297605} (hK : w485098 (w349048 y) K) {c : B → v297605}
    (hc : ∀ b, c b ∈ K b) {C τ η : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      w952187 F.tov412880 (T.w857491 n) y node (c ∘ node) (n * C) 0) (w551961 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hP : ∀ b, Bornology.IsBounded (P b))
    (hKP : ∀ b, w136327.v092244 (c b) τ '' K b ⊆ P b) :
    ∃ ψ : w838692 (w349048 y) B (Flat.w844658 y), ψ.w024565 F.tov412880 Subtype.val id ∧
      ψ.val T (w186413 y) ≤ (1 - τ) * w389865 F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → w349048 y),
        (∀ a, (pos a : v297605) ∈ P b) → ψ.I b pos ≤ w772680 (P b) + η := by
  classical
  obtain ⟨w652736, w807459, e₀⟩ := v413367 F h0 hy hK
  choose S w901280 hSK w939350 using fun b => w940279 (hK b).2.1.isBounded (hK b).1 hη
  have hm : ∀ a : Σ b, S b, (a.2 : v297605) ∈ K a.1 := fun a => hSK a.1 a.2.2
  have hr : ∀ b, K b ⊆ w349048 y := fun b => (hK b).2.2.2
  let p : (Σ b, S b) → w349048 y := fun a => ⟨w136327.v092244 (c a.1) τ a.2,
    convex_convexHull ℝ _ (hr _ (hm a)) (hr _ (hc a.1)) (by linarith) w551961 (by ring)⟩
  obtain ⟨ψ, hψ, w107972, hI⟩ := w408546 F h0 hy Sigma.fst p
    (s := (1 - τ) * w389865 F T y K + τ * C) (r := fun b => (1 - τ) * w772680 (K b)) fun n => by
      intro M _ w801339 u θ w713276
      have h3 := w136327.w069489 (w807459.w411369 F hy (w136327.w825182 h0 n)
        (w186413 y) Sigma.fst (fun a => ⟨a.2, hr _ (hm a)⟩) hm) (hC _ Sigma.fst n) w551961 hτ1
        M w801339 u θ w713276
      simp only [w652736.pow, e₀, Pi.zero_apply, mul_zero, add_zero] at h3
      exact h3.trans_eq (by ring)
  refine ⟨ψ, hψ, w107972, ?_⟩
  intro b A _ _ q hq
  obtain ⟨s₀, hs₀⟩ := w901280 b
  have : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, s₀, hs₀⟩, rfl⟩⟩
  have h1 := w136327.w533496 hy hψ b (hP b) q hq
    (fun a : {a : Σ b, S b // a.1 = b} => p a) fun a => by
      obtain ⟨⟨b', s, hs⟩, rfl⟩ := a
      exact hKP b' ⟨s, hSK b' hs, rfl⟩
  have h3 := w217900 (K := w136327.v092244 (c b) τ '' (S b : Set v297605)) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨⟨b, s, hs⟩, rfl⟩, rfl⟩)
    (Set.finite_range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => p a)).isBounded
  rw [w136327.w431328 (S b).finite_toSet.isBounded (Finset.coe_nonempty.2 (w901280 b)) _ hτ1]
    at h3
  nlinarith [mul_le_mul_of_nonneg_left (w939350 b) (sub_nonneg.2 hτ1), hI b, mul_nonneg w551961 hη.le]

private theorem w060018 {K P : B → Set v297605} (hK : w485098 (w349048 y) K) {c : B → v297605}
    (hc : ∀ b, c b ∈ K b) {C τ : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      w952187 F.tov412880 (T.w857491 n) y node (c ∘ node) (n * C) 0) (w551961 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, w136327.v092244 (c b) τ '' K b ⊆ P b) :
    w389865 F T y P ≤ (1 - τ) * w389865 F T y K + τ * C := by
  choose Ψ hΨ w107972 hI using fun i : ℕ => w423499 F h0 hy hK hc hC w551961 hτ1
    (η := 1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat hP hKP
  obtain ⟨ψ, hψ, hle⟩ := w656921 F hy (hyperfilter ℕ) Ψ hΨ (K := P)
    (by
      intro b A _ _ pos hp ε hε
      exact (w004899 hε).mono fun i hi => (hI i b A pos hp).trans (by linarith))
    (w186413 y) fun ε hε => .of_forall fun i => (w107972 i).trans (le_add_of_nonneg_right hε.le)
  exact (w901737 F hψ).trans hle

theorem w909430 {K : B → Set v297605} (hK : w485098 (w349048 y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset v297605, (∀ b, (S b).Nonempty ∧ (S b : Set v297605) ⊆ K b) ∧
      w389865 F T y (fun b => convexHull ℝ (S b : Set v297605)) ≤ w389865 F T y K + ε := by
  choose c hc w724196 using fun b =>
    w136327.w214105 (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, w819175, hC⟩ := w136327.w596258 F.tov412880 T y c
  have w186227 : 0 < C + ε := by linarith
  have w551961 : 0 < ε / (C + ε) := div_pos hε w186227
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one w186227).2 (by linarith)
  choose S w901280 hSK hsub using fun b => w724196 b _ w551961 hτ1
  refine ⟨S, fun b => ⟨w901280 b, hSK b⟩, ?_⟩
  have h1 := w060018 F h0 hy hK hc hC w551961.le hτ1
    (P := fun b => convexHull ℝ (S b : Set v297605))
    (fun b => ((S b).finite_toSet.isCompact_convexHull ℝ).isBounded) hsub
  obtain ⟨ψ, -, e⟩ := v413367 F h0 hy hK
  have w120671 : 0 ≤ w389865 F T y K := e ▸ ψ.v479103 _ _
  have w533035 : ε / (C + ε) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ w186227]; nlinarith
  nlinarith [mul_nonneg w551961.le w120671]
end

end w357961.v174784

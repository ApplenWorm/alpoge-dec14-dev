import P.M76958
import P.M99357
import P.M57893
import P.M72093
import P.M58304

set_option autoImplicit false
noncomputable section
namespace w399838.U.w532059
open w581521 MvPolynomial
open w299695 (w042895 Le w409063)
open w810138.F (w357546 w704162 v807956)
variable {Y Y' κ : Type} {j : ℕ}

section
variable {𝒳 V : Set Y} {θ : Y → κ → ℂ} {𝓕 : Set (Y → ℂ)}
theorem w042137 (h : w810138.F.v556251 𝒳 𝓕 V) : V ⊆ 𝒳 := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem w215508 {τ : Fin j → Y} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : Y} (hx : x ∈ V) (l : Fin j) : Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]
variable (θ)
def w857491 (τ : Fin j → Y) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
def w070671 (V : Set Y) (P : MvPolynomial (Fin j → κ) ℂ) : Prop := ∃ τ : Fin j → Y, (∀ i, τ i ∈ V) ∧ eval (w857491 θ τ) P ≠ 0
theorem w367446 {P : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (τ : Fin j → Y) (i : Fin j) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ x, eval (θ x) Q = eval (w857491 θ (Function.update τ i x)) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) P, by
    simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [w857491, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
variable {θ}
theorem w694028 {Θ : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hΘ : Θ.IsHomogeneous k) (nz : w070671 θ V Θ) {S : Set Y} (s : S ⊆ V)
    (z : ∀ τ : Fin j → Y, (∀ i, τ i ∈ S) → eval (w857491 θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a : Fin j → Y, (∀ i, a i ∈ V) ∧ eval (w857491 θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact nz.imp fun a h => ⟨h.1, h.2, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, w087246, w105579⟩ := w367446 θ hΘ a i
      by_contra hc
      refine hn ⟨Q, w087246, ⟨a i, a1 i, by rwa [w105579, Function.update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, w215508 a1 i (s hx), w105579 x ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i => e i (Finset.mem_univ i))
theorem w920557 (n1 : w810138.F.w966260) (no : w810138.F.w937705 𝒳 𝓕) (w060384 : Set Y → Prop) {W₀ : Set Y} (h : w810138.F.w989219 𝒳 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ w810138.F.w061664 𝒳 𝓕 w060384 V W ∧ w810138.F.w316019 𝒳 𝓕 w060384 W ≤ w810138.F.w316019 𝒳 𝓕 w060384 W₀ := by
  have w236842 : BddAbove (w810138.F.dim 𝒳 𝓕 '' {W | w810138.F.w989219 𝒳 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ w810138.F.w316019 𝒳 𝓕 w060384 W ≤ w810138.F.w316019 𝒳 𝓕 w060384 W₀}) :=
    ⟨w810138.F.dim 𝒳 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 Y 𝒳 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨w247127, w187560, w850106, w392929⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) w236842
  refine ⟨W, w187560, ⟨w247127, w850106, fun W' u v w => lt_of_le_of_lt w392929 (not_le.1 fun z => ?_)⟩, w392929⟩
  exact absurd (((n1 Y 𝒳 𝓕 no).2.2.2.2 W w247127).2 W' u v) (not_lt.2 ((le_csSup w236842 ⟨W', ⟨u, w187560.trans v.le, w, z⟩, rfl⟩).trans e.ge))
variable (hV : w810138.F.w989219 𝒳 (w357546 θ) V)
include hV
theorem both {P Q : MvPolynomial κ ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
    (pa : eval (θ a) P ≠ 0) (w477336 : eval (θ b) Q ≠ 0) : ∃ x ∈ V, eval (θ x) P ≠ 0 ∧ eval (θ x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial κ ℂ} {k : ℕ}, P.IsHomogeneous k → w810138.F.v556251 𝒳 (w357546 θ) {τ ∈ 𝒳 | eval (θ τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (θ τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (θ x) P = 0
    · exact Or.inl ⟨w042137 hV.1 hx, e⟩
    · exact Or.inr ⟨w042137 hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, w477336 (h hb).2]
theorem w663766 {P Q : MvPolynomial (Fin j → κ) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : w070671 θ V P)
    (q : w070671 θ V Q) : w070671 θ V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → Y, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (w857491 θ a) P ≠ 0 ∧ eval (w857491 θ b) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, w747348, w583709⟩ := q
      exact ⟨a, b, a1, w747348, a2, w583709, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, w747348, a2, w583709, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := w367446 θ hP a i
      obtain ⟨Q', w087246, w105579⟩ := w367446 θ hQ b i
      obtain ⟨x, hx, x1, w838305⟩ := both hV p1 w087246 (a1 i) (w747348 i) (by rwa [p2, Function.update_eq_self]) (by rwa [w105579, Function.update_eq_self])
      refine ⟨_, _, w215508 a1 i hx, w215508 w747348 i hx, p2 x ▸ x1, w105579 x ▸ w838305, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, w583709, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 w583709⟩
theorem w754899 (η : Y' → (Fin j → κ) → ℂ) (d : ℕ) (t : Finset (Set Y'))
    (h : ∀ W ∈ t, ∃ P, w042895 Set.univ d P ∧ w070671 θ V P ∧ ∀ T ∈ W, eval (η T) P = 0) : ∃ (Θ : MvPolynomial (Fin j → κ) ℂ) (k : ℕ),
      k ≤ t.card * d ∧ Θ.IsHomogeneous k ∧ w070671 θ V Θ ∧ ∀ W ∈ t, ∀ T ∈ W, eval (η T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, w560602⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, w747348, w583709⟩, -⟩, w462446, w810668⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul w583709,
      w663766 hV a2 w583709 a3 w462446, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [w810668 T hT, mul_zero]
    · rw [w560602 W' m T hT, zero_mul]
end

theorem w470592 (k x : ℕ) : w299695.w731930 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, w299695.w835149, pow_add]
    have h1 : 2 ^ w299695.w731930 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ w299695.w731930 k x = z at h1 ⊢
    omega
theorem w214441 {k R a : ℕ} (B : w524132 R) (h : Le k R a) (u : k ≤ R) : a ≤ A 1 R :=
  ((h B).trans (w470592 k R)).trans (((ack_mono_right 4 (((show R + k ≤ 2 * R + 3 by omega).trans (ack_two R).ge).trans
    (ack_mono_left R (show 2 ≤ 4 + 1 by norm_num)))).trans (ack_succ_succ 4 R).ge).trans (ack_succ_right_le_ack_succ_left (4 + 1) R))

structure w467740 (D : w063846) (θ : w295602 D.n ℝ → κ → ℂ) : Prop where
  mono : ∀ W W', W ⊆ W' → w293545 D θ W ≤ w293545 D θ W'
  al : ∀ U y, D.w496948 U y → w810138.F.v556251 D.X (w357546 θ) (w059429 (D.w499190 3) (D.v460018 U y)) ∧ w293545 D θ (w059429 (D.w499190 3) (D.v460018 U y)) = D.w457948 U y
  sp : ∀ S, D.w060384 S ↔ ∃ U y, D.w668408 U y ∧ S = w059429 (D.w499190 3) (D.v460018 U y)
  le : ∀ p ∈ D.X, IsLeast {S | D.w060384 S ∧ p ∈ S} (D.w245002 p)
variable {D : w063846} {θ : w295602 D.n ℝ → κ → ℂ} {p q : w295602 D.n ℝ} {W : Set (w295602 D.n ℝ)} {U : w508236 D.n}
theorem w679049 (f : w409063) (bs : w006228) (w095070 : w288750) (alg : w581521.w655437) (t0 : w581521.F.w321718) [Fintype κ] {𝒯} (w097175 : w810138.F.v827334 D.X θ 𝒯)
    (h : ∀ W, w234091.w056596 D 3 W ↔ w810138.F.v556251 D.X (w357546 θ) W) : w467740 D θ := by
  obtain ⟨r, θ', w942810, b⟩ := bs D 3 three_pos dvd_rfl
  have e : w810138.F.v556251 D.X (w357546 θ) = w810138.F.v556251 D.X (w357546 θ') := funext fun W =>
    propext ((h W).symm.trans (w095070 D 3 _ θ' w942810 three_pos dvd_rfl b W).symm)
  have d : ∀ W, w810138.F.dim D.X (w357546 θ) W = w810138.F.dim D.X (w357546 θ') W := fun W => by simp only [w810138.F.dim, w810138.F.v043199, w810138.F.w989219, e]
  obtain ⟨t1, t2⟩ := t0 D 3 _ θ' w942810 three_pos dvd_rfl b rfl
  exact ⟨(f.w398042 _ _ _ (f.w602140 _ _ _ _ _ w097175).1).2.2.2.1, fun U y n => let ⟨u, v⟩ := alg D 3 _ θ' w942810 three_pos dvd_rfl b U y n
    ⟨(congrFun e _).mpr u.1, (d _).trans v⟩, t1, fun p m => (t2 p m).1⟩
theorem top (h : p ∈ D.X) : D.w668408 ⊤ p ∧ D.X ⊆ w059429 (D.w499190 3) (D.v460018 ⊤ p) :=
  ⟨⟨h, fun _ _ _ _ => trivial, L.w889875⟩, fun _ m => v286093.w828154 _ _ ⟨m, L.w889875⟩⟩
variable (s : w467740 D θ)
include s
theorem w467740.v696560 (h : p ∈ D.X) : w293545 D θ (D.w245002 p) = D.sd p := (s.al _ p (L.w115923 (L.w958473 h))).2
theorem w467740.low (h : p ∈ W) (w : W ⊆ D.X) : (D.sd p : ℤ) - w293545 D θ W ≤ w309973 D θ W := by
  obtain ⟨S, s1, s2, w624511⟩ := Nat.sInf_mem (s := {n | ∃ S, D.w060384 S ∧ W ⊆ S ∧ w810138.F.dim D.X (w357546 θ) S = n})
    ⟨_, _, (s.sp _).2 ⟨_, _, (top (w h)).1, rfl⟩, w.trans (top (w h)).2, rfl⟩
  exact sub_le_sub_right (Nat.cast_le.2 (((s.v696560 (w h)).ge.trans (s.mono _ _ ((s.le p (w h)).2 ⟨s1, s2 h⟩))).trans w624511.le)) _
theorem w467740.up (a : D.w668408 U p) (w : W ⊆ w059429 (D.w499190 3) (D.v460018 U p)) : w309973 D θ W ≤ D.w457948 U p - w293545 D θ W :=
  sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, D.w060384 S ∧ W ⊆ S ∧ w810138.F.dim D.X (w357546 θ) S = n})
    ⟨_, (s.sp _).2 ⟨_, _, a, rfl⟩, w, (s.al _ _ (L.w115923 a)).2⟩)) _
theorem w467740.w788870 (h : p ∈ D.X) (h' : q ∈ D.X) (o : p ∈ w059429 (D.w499190 3) {q}) : D.sd p ≤ D.sd q :=
  let ⟨γ, u, _, v, w⟩ := o
  ((s.v696560 h).ge.trans (s.mono _ _ ((s.le p h).2 ⟨(s.le q h').1.1, γ, u, q, v286093.w529582 h', w.trans (congrArg _ v)⟩))).trans (s.v696560 h').le
theorem w467740.w397363 [Fintype κ] (w303567 : w810138.F.w513889) (c : w810138.F.v556251 D.X (w357546 θ) W) : ∃ t : Set ℂ, t.Countable ∧ ∀ K : Subfield ℂ, t ⊆ K →
    ∀ S ∈ insert W {S | D.w060384 S}, ∀ p ∈ S, v807956 D.X θ K p ⊆ S := by
  have : Countable (w508236 D.n) := Function.Surjective.countable (f := fun t : Finset (w295602 D.n ℚ) => Submodule.span ℚ (t : Set (w295602 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  choose! t ht using fun S (m : S ∈ insert W {S | D.w060384 S}) => (((w303567 _ κ D.X θ).1 S) (m.elim (fun e => e ▸ c) fun m =>
    let ⟨_, _, a, e⟩ := (s.sp S).1 m; e ▸ (s.al _ _ (L.w115923 a)).1)).1
  refine ⟨⋃ S ∈ insert W {S | D.w060384 S}, ↑(t S), Set.Countable.biUnion (Set.Countable.insert _ (Set.Countable.mono (s₁ := {S | D.w060384 S})
    (fun S m => m.imp fun _ e => e.2.2.symm) (Set.countable_range fun U => w059429 (D.w499190 3) (v232593 D.L D.y₀ U)))) fun S _ => (t S).countable_toSet,
    fun K h S m p u x w => ?_⟩
  obtain ⟨T, t1, t2⟩ := ht S m
  refine t2.ge ⟨w.1, fun f v => w.2 f ?_ ((t2.le u).2 f v)⟩
  obtain ⟨k, P, a, b, e⟩ := t1 v
  exact ⟨k, P, a, fun n => Subfield.closure_le.2 ((Set.subset_biUnion_of_mem (u := fun S => (t S : Set ℂ)) m).trans h) (b n), e⟩
omit s

theorem w442403 (f : w409063) (bs : w006228) (w095070 : w288750) (alg : w581521.w655437) (t0 : w581521.F.w321718) (w497427 : w581521.F.w973823) (w811016 : w581521.F.w753698) (w938053 : w280213) (up : w335341)
    (low : w687506) (gen : w802107) : w369628 := fun D E j e C w855738 μ R V Z hR hM hj hV w512847 w823839 w517678 ⟨w802905, w538570, w179563⟩ => by
  classical
  obtain ⟨⟨𝒯, w097175⟩, dq, cl, w557745⟩ := w938053 D E j e C w855738
  have b := (C.base 3 three_pos dvd_rfl).1
  have w563522 := w679049 f bs w095070 alg t0 b.model fun W => (w095070 D 3 _ _ _ three_pos dvd_rfl b W).symm
  have w392112 := w679049 f bs w095070 alg t0 w097175 cl
  replace up := up D E j e C w855738
  replace low := low D E j e C w855738
  replace gen := gen D E j e C w855738
  have e0 : ∀ p, v458770 e (C.θ 3) (w283160 e p) = w857491 (C.θ 3) p := fun p => funext fun c => by simp only [v458770, w283160, w857491, Equiv.symm_apply_apply]
  have c0 : Fintype.card (Fin j → Fin (C.r 3)) ≤ R := by simpa using hM
  have w034423 := fun p => (w855738.2.1 p).2
  beta_reduce at gen
  generalize v458770 e (C.θ 3) = η at *
  obtain ⟨t, t1, t2⟩ := w392112.w397363 f.w177008 w512847
  obtain ⟨K, K1, K2, w513889⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ t ⊆ K := by
    have : Countable (Subfield.closure t) := Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le t1.le_aleph0 le_rfl))
    exact ⟨_, w299695.w350316.w963267 (Subfield.closure t), w299695.w350316.w642057 _, fun x m =>
      IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure m⟩ : Subfield.closure t)⟩
  have w053395 := fun p m => t2 K w513889 _ (Or.inr (w392112.le p m).1.1) p (w392112.le p m).1.2
  have sV := w042137 hV.1
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ U y, D.w496948 U y ∧ V ⊆ w059429 (D.w499190 3) (D.v460018 U y) ∧ D.w457948 U y = k :=
    ⟨_, ⊤, x, L.w115923 (top (sV hx)).1, sV.trans (top (sV hx)).2, rfl⟩
  obtain ⟨U, y₀, n, hl, w568829⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen (fun _ => V) K K1 K2 fun _ => hV
  have lo := low V p₀ _ hV (fun i => (g1 i).1) (fun U' y a b => Nat.find_min' ex ⟨U', y, a, b, rfl⟩)
    fun τ h => w053395 _ (w034423 p₀ fun i => sV (g1 i).1) (g2 τ h)
  rw [← w568829] at lo
  obtain ⟨Θ, k, u1, w780697, w991243, u4⟩ := w754899 hV η ((R + 2) ^ w056784.A.w219224 (Fintype.card (Fin j → Fin (C.r 3))))
    (w802905.toFinset.filter fun W => w283160 e p₀ ∉ W) fun W m => by
    obtain ⟨m1, w066881⟩ := Finset.mem_filter.1 m
    have w894543 := w802905.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := w056784.A.w145985 f w097175 w894543.1 (Nat.add_le_add_right c0 2) fun c =>
      let ⟨_, P, a, b, ⟨⟨k, u, v⟩, w⟩, z⟩ := w179563 W w894543 c
      ⟨P, b, ⟨⟨k, (u.trans (Nat.cast_le.1 a)).trans le_self_add, v⟩, w⟩, z⟩
    by_contra hc
    exact w066881 (c2.superset ⟨w034423 p₀ fun i => sV (g1 i).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, e0 p₀ ▸ P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  obtain ⟨Q, w087246, w105579, w358612⟩ := w694028 w780697 w991243 (S := {y | ∃ W, (w734571 D (C.θ 3) W ∧ W ⊆ V ∧ w309973 D (C.θ 3) W < w309973 D (C.θ 3) V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using hτ
    obtain ⟨p, h1, h2, h3⟩ := gen W K K1 K2 fun i => (hW i).1
    have w119351 := fun i => (hW i).2.1 (h1 i).1
    have bp := w034423 p fun i => sV (w119351 i)
    obtain ⟨W', w187560, w247127, w850106⟩ := w920557 f.w398042 (f.w602140 _ _ _ _ _ w097175).1 E.w060384 ((f.w508321 _ _ _ _ _ w097175).2 dq K K2 _ bp).1
      (t2 K w513889 Z (Or.inl rfl) _ (w823839 p w119351))
    rw [← e0]
    refine u4 W' (Finset.mem_filter.2 ⟨w802905.mem_toFinset.2 w247127, fun m => ?_⟩) _ (w187560 (h2 τ hτ))
    choose γ w575353 q r1 r2 using fun i => hl (w119351 i)
    have e1 := w392112.w788870 bp (w034423 q fun i => (r1 i).1) ((w557745 q p).2 fun i => ⟨γ i, w575353 i, _, rfl, r2 i⟩)
    have u := up U y₀ q n r1
    have s1 : ∑ i, (Module.finrank ℂ ↥(D.slice U (q i) ⊓ D.slice (D.v804134 (q i)) (q i)) + (w293545 D (C.θ 3) V + 1)) ≤
        ∑ i, (w293545 D (C.θ 3) (W i) + D.w457948 U y₀) := Finset.sum_le_sum fun i _ => by
      obtain ⟨a1, a2⟩ := (w497427 D U y₀ n).1 _ (r1 i)
      obtain ⟨a3, w560602⟩ := (w811016 D U (q i)).2 a1
      have a := w563522.up a3 (W := V) fun y m => let ⟨δ, u, z, v, w⟩ := hl m
        ⟨δ, u, z, ⟨v.1, v286093.w627527 le_sup_left ((v286093.w898133 (r1 i).2).ge v).2⟩, w⟩
      have b := w563522.low (h1 i).1 ((hW i).2.1.trans sV)
      have c := (hW i).2.2
      have d := w563522.w788870 (r1 i).1 (sV (w119351 i)) ⟨(γ i)⁻¹, inv_mem (w575353 i), _, rfl, by rw [r2 i, ← v286093.w963817, inv_mul_cancel, v286093.v834731]⟩
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one] at s1
    have a := (w392112.low m (w042137 w247127.1.1)).trans (w850106.trans (w392112.up (L.w958473 bp) (w053395 _ bp)))
    have b := w517678 W' w247127.2.1 w247127.1
    rw [show E.w457948 (E.v804134 (w283160 e p)) (w283160 e p) = E.sd (w283160 e p) from rfl] at a
    omega
  refine ⟨Q, ⟨⟨k, u1.trans (w214441 (k := 8) hR (Le.mul (Le.v570375 ((Finset.card_filter_le _ _).trans ?_))
    (Le.pow (Le.add (Le.v570375 le_rfl) Le.v952775) (Le.mul (Le.pow Le.v952775 (Le.mul (Le.add (Le.v570375 c0) Le.v952775) (Le.add (Le.v570375 c0) Le.v952775)))
      (Le.pow (Le.add (Le.v570375 c0) Le.v952775) Le.v952775)))) (le_trans (by norm_num) hR)), w087246⟩, fun _ => trivial⟩, w105579,
    fun W a b c y m => w358612 y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Nat.cast_le, Set.ncard_eq_toFinset_card _ w802905] at w538570

end w399838.U.w532059

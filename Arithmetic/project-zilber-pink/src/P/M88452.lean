import P.M15935
import P.M64325

set_option autoImplicit false
noncomputable section
namespace w837530.w589179
open w810138 MvPolynomial
open Function hiding eval
open w299695 (w409063)
open w228282 (w145791)
open w228282.v542856 (w042137)
open w810138.F (w357546 v807956)
variable {P κ : Type} {j k : ℕ} {Y : Set P} {𝒯 : Finset (Finset κ)} (θ : P → κ → ℂ)

abbrev w857491 (τ : Fin j → P) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
abbrev w043532 (j : ℕ) (Y : Set P) : Set (Fin j → P) := Set.univ.pi fun _ => Y
theorem w215508 {W : Fin j → Set P} {τ : Fin j → P} (h : τ ∈ Set.univ.pi W) {i : Fin j} {x : P} (hx : x ∈ W i) :
    update τ i x ∈ Set.univ.pi W := fun l _ => by
  by_cases e : l = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact h l trivial
theorem w367446 {Q : MvPolynomial (Fin j → κ) ℂ} (h : Q.IsHomogeneous k) (τ : Fin j → P) (i : Fin j) :
    ∃ Q' : MvPolynomial κ ℂ, Q'.IsHomogeneous k ∧ ∀ x, eval (θ x) Q' = eval (w857491 θ (update τ i x)) Q := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) Q, by
    simpa only [one_mul] using h.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · Q) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [w857491, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)])
theorem w238639 {Q : MvPolynomial κ ℂ} (h : Q.IsHomogeneous k) (c : Fin j → κ) (i : Fin j) (τ : Fin j → P) :
    eval (w857491 θ τ) (rename (update c i) Q) = (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) ^ k * eval (θ (τ i)) Q := by
  rw [eval_rename, ← w145791 h]
  refine congrArg (eval · Q) (funext fun t => ?_)
  change ∏ l, θ (τ l) (update c i t l) = _ * _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)])
theorem w131620 {Q : MvPolynomial κ ℂ} (h : Q.IsHomogeneous k) (a : Prop) : F.v556251 Y (w357546 θ) {x ∈ Y | a → eval (θ x) Q = 0} :=
  ⟨{f | a ∧ f = fun τ => eval (θ τ) Q}, fun _ e => ⟨k, Q, h, fun _ => trivial, e.2⟩, Set.ext fun x => and_congr_right fun _ =>
    ⟨fun u f e => by rw [e.2]; exact u e.1, fun u e => u _ ⟨e, rfl⟩⟩⟩
variable {θ}
theorem w694028 {Θ : MvPolynomial (Fin j → κ) ℂ} (hΘ : Θ.IsHomogeneous k) {V S : Set P} {p : Fin j → P} (m : p ∈ w043532 j V)
    (nz : eval (w857491 θ p) Θ ≠ 0) (s : S ⊆ V) (z : ∀ τ ∈ w043532 j S, eval (w857491 θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a ∈ w043532 j V, eval (w857491 θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨p, m, nz, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, w087246, w105579⟩ := w367446 θ hΘ a i
      by_contra hc
      refine hn ⟨Q, w087246, ⟨a i, a1 i trivial, by rwa [w105579, update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, w215508 a1 (i := i) (s hx), w105579 x ▸ x0, fun l hl => ?_⟩⟩
      rw [update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i _ => e i (Finset.mem_univ i))
theorem w920557 (n1 : F.w966260) {𝓕 : Set (P → ℂ)} (no : F.w937705 Y 𝓕) (w060384 : Set P → Prop) {V W₀ : Set P} (h : F.w989219 Y 𝓕 W₀)
    (s : W₀ ⊆ V) : ∃ W, W₀ ⊆ W ∧ F.w061664 Y 𝓕 w060384 V W ∧ F.w316019 Y 𝓕 w060384 W ≤ F.w316019 Y 𝓕 w060384 W₀ := by
  have w236842 : BddAbove (F.dim Y 𝓕 '' {W | F.w989219 Y 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ F.w316019 Y 𝓕 w060384 W ≤ F.w316019 Y 𝓕 w060384 W₀}) :=
    ⟨F.dim Y 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 P Y 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨w247127, w187560, w850106, w392929⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) w236842
  refine ⟨W, w187560, ⟨w247127, w850106, fun W' u v w => lt_of_le_of_lt w392929 (not_le.1 fun z => ?_)⟩, w392929⟩
  exact absurd (((n1 P Y 𝓕 no).2.2.2.2 W w247127).2 W' u v) (not_lt.2 ((le_csSup w236842 ⟨W', ⟨u, w187560.trans v.le, w, z⟩, rfl⟩).trans e.ge))
theorem w199134 {𝓕 : Set (P → ℂ)} {w060384 : Set P → Prop} {S W : Set P} (h : w060384 S) (w : W ⊆ S) :
    F.w316019 Y 𝓕 w060384 W ≤ F.dim Y 𝓕 S - F.dim Y 𝓕 W ∧ ∃ S, w060384 S ∧ W ⊆ S ∧ F.w316019 Y 𝓕 w060384 W = F.dim Y 𝓕 S - F.dim Y 𝓕 W := by
  obtain ⟨T, a, b, c⟩ := Nat.sInf_mem (s := {n | ∃ S, w060384 S ∧ W ⊆ S ∧ F.dim Y 𝓕 S = n}) ⟨_, S, h, w, rfl⟩
  exact ⟨sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, w060384 S ∧ W ⊆ S ∧ F.dim Y 𝓕 S = n}) ⟨S, h, w, rfl⟩)) _,
    T, a, b, by rw [c]; rfl⟩
theorem w479638 {Z : Set (Fin j → P)} (h : F.v556251 (w043532 j Y) (w357546 (w857491 θ)) Z) {τ : Fin j → P} (m : τ ∈ w043532 j Y) (i : Fin j) :
    F.v556251 Y (w357546 θ) {x ∈ Y | update τ i x ∈ Z} := by
  obtain ⟨T, t1, rfl⟩ := h
  refine ⟨(fun f x => f (update τ i x)) '' T, ?_, Set.ext fun x => and_congr_right fun hx => ?_⟩
  · rintro _ ⟨f, a, rfl⟩
    obtain ⟨k, Q, w087246, -, rfl⟩ := t1 a
    obtain ⟨Q', a, b⟩ := w367446 θ w087246 τ i
    exact ⟨k, Q', a, fun _ => trivial, funext fun x => by beta_reduce; exact (b x).symm⟩
  · rw [Set.forall_mem_image]
    exact ⟨fun u f a => u.2 f a, fun u => ⟨w215508 m hx, fun f a => u a⟩⟩
theorem w324742 {Z : Set (Fin j → P)} (h : F.v556251 (w043532 j Y) (w357546 (w857491 θ)) Z) {p p' : Fin j → P} (m : p ∈ w043532 j Y) (m' : p' ∈ Z)
    (e : ∀ i, w478944 (θ (p i)) (θ (p' i))) : p ∈ Z := by
  obtain ⟨T, t1, rfl⟩ := h
  choose s s0 s1 using e
  refine ⟨m, fun f a => ?_⟩
  obtain ⟨k, Q, w087246, -, rfl⟩ := t1 a
  have z := m'.2 _ a
  beta_reduce at z ⊢
  rw [show w857491 θ p' = (∏ i, s i) • w857491 θ p from funext fun c => by simp [w857491, s1, Finset.prod_mul_distrib], w145791 w087246] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => s0 i))
variable (w097175 : F.v827334 Y θ 𝒯) {W : Fin j → Set P}
include w097175
theorem w645856 (h : ∀ i, F.v556251 Y (w357546 θ) (W i)) : F.v556251 (w043532 j Y) (w357546 (w857491 θ)) (Set.univ.pi W) := by
  refine ⟨{f | f ∈ w357546 (w857491 θ) ∧ ∀ p ∈ Set.univ.pi W, f p = 0}, fun _ a => a.1, Set.ext fun p =>
    ⟨fun m => ⟨fun i _ => w042137 (h i) (m i trivial), fun f a => a.2 p m⟩, fun m i _ => ?_⟩⟩
  obtain ⟨T, t1, t2⟩ := h i
  refine t2.ge ⟨m.1 i trivial, fun f a => ?_⟩
  obtain ⟨k, Q, w087246, -, rfl⟩ := t1 a
  choose c hc using fun l => ne_iff.1 (w097175.ne _ (m.1 l trivial))
  have z := m.2 (fun τ => eval (w857491 θ τ) (rename (update c i) Q)) ⟨⟨k, _, w087246.rename_isHomogeneous, fun _ => trivial, rfl⟩, fun q hq => by
    have u := (t2.le (hq i trivial)).2 _ a
    beta_reduce at u ⊢
    rw [w238639 θ w087246, u, mul_zero]⟩
  beta_reduce at z ⊢
  rw [w238639 θ w087246] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hc l))
theorem w537607 (h : ∀ i, F.w989219 Y (w357546 θ) (W i)) : F.w989219 (w043532 j Y) (w357546 (w857491 θ)) (Set.univ.pi W) := by
  have c := w645856 w097175 fun i => (h i).1
  refine ⟨c, Set.univ_pi_nonempty_iff.2 fun i => (h i).2.1, fun A B hA hB s => by_contra fun hn => ?_⟩
  have key : ∀ t : Finset (Fin j), ∃ a ∈ Set.univ.pi W, ∃ b ∈ Set.univ.pi W, a ∉ A ∧ b ∉ B ∧ ∀ i ∈ t, a i = b i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := Set.not_subset.1 (not_or.1 hn).1
      obtain ⟨b, w747348, w583709⟩ := Set.not_subset.1 (not_or.1 hn).2
      exact ⟨a, a1, b, w747348, a2, w583709, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, b, w747348, a2, w583709, e⟩ := ih
      obtain ⟨x, x1, w838305⟩ := Set.not_subset.1 fun u => ((h i).2.2 _ _ (w479638 hA (w042137 c a1) i) (w479638 hB (w042137 c w747348) i) u).elim
        (fun v => a2 (by simpa using (v (a1 i trivial)).2)) fun v => w583709 (by simpa using (v (w747348 i trivial)).2)
      have w848998 := w042137 (h i).1 x1
      refine ⟨_, w215508 a1 x1, _, w215508 w747348 x1, fun v => w838305 (Or.inl ⟨w848998, v⟩), fun v => w838305 (Or.inr ⟨w848998, v⟩), fun l hl => ?_⟩
      simp only [update_apply]
      split_ifs with u
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left u)]
  obtain ⟨a, a1, b, -, a2, w583709, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact (s a1).elim a2 w583709
theorem w898034 (j : ℕ) : ∃ w942810, F.v827334 (w043532 j Y) (w857491 θ) w942810 := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, fun z h h0 => ?_, fun z h => ?_, ?_⟩
  · choose c hc using fun i => ne_iff.1 (w097175.ne _ (h i trivial))
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) (congrFun h0 c)
  · choose T hT hT' using fun i => w097175.w344779 _ (h i trivial)
    exact ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, Finset.prod_ne_zero_iff.2 fun c hc =>
      Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)⟩
  rintro x x0 ⟨T', m, hx⟩ rel
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 m
  replace hT := Fintype.mem_piFinset.1 hT
  obtain ⟨c0, hc0, w344779⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧ ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
    by_cases hE : ∃ l, T l = ∅
    · obtain ⟨l, hl⟩ := hE
      obtain ⟨c0, hc0⟩ := ne_iff.1 x0
      exact ⟨c0, hc0, fun _ => ⟨∅, hl ▸ hT l, by simp⟩⟩
    choose c hc using fun l => Finset.nonempty_iff_ne_empty.2 fun e => hE ⟨l, e⟩
    have u := Finset.prod_ne_zero_iff.1 hx
    refine ⟨c, u _ (Fintype.mem_piFinset.2 hc), fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht =>
      u _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
    by_cases h : l = i
    · subst h; rwa [update_self]
    · rw [update_of_ne h]; exact hc l
  have w228768 : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := fun c d i => by
    have h := rel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
      (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) fun τ _ => by
        simp only [map_sub, map_mul, eval_X, w857491, ← Finset.prod_mul_distrib]
        refine sub_eq_zero.2 (Finset.prod_congr rfl fun l _ => ?_)
        by_cases h : l = i
        · subst h; simp [mul_comm]
        · simp [update_of_ne h]
    simpa only [map_sub, map_mul, eval_X, sub_eq_zero] using h
  have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
      x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := fun c s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
      have h := w228768 (fun l => if l ∈ s then c0 l else c l) c0 i
      rw [show update (fun l => if l ∈ s then c0 l else c l) i (c0 i) = fun l => if l ∈ insert i s then c0 l else c l from
        funext fun l => by
          by_cases hl : l = i
          · subst hl; simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]] at h
      simp only [hi, ↓reduceIte] at h
      linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
  choose τ hτ s s0 hs using fun i => w097175.image (fun t => x (update c0 i t)) (fun h => hc0 (by simpa using congrFun h (c0 i))) (w344779 i)
    fun k Q hQ hV => (eval_rename _ _ _).symm.trans (rel k (rename (update c0 i) Q) hQ.rename_isHomogeneous fun τ m =>
      (w238639 θ hQ c0 i τ).trans (mul_eq_zero_of_right _ (hV _ (m i trivial))))
  refine ⟨τ, fun i _ => hτ i, x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i, mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0)))
    (Finset.prod_ne_zero_iff.2 fun i _ => s0 i), funext fun c => ?_⟩
  have hd := dec c Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
  have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun (hs i) (c i)
  change x c = _ * ∏ i, θ (τ i) (c i)
  rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
  ring
variable [Fintype κ] (fx : w409063)
include fx
theorem w422771 (n : ℕ) : ∀ W : Fin j → Set P, (∀ i, F.w989219 Y (w357546 θ) (W i)) → n ≤ ∑ i, F.dim Y (w357546 θ) (W i) →
    n ≤ F.dim (w043532 j Y) (w357546 (w857491 θ)) (Set.univ.pi W) := by
  obtain ⟨w942810, w524794⟩ := w898034 w097175 j
  have n1 := (fx.w398042 _ _ _ (fx.w602140 _ _ _ _ _ w097175).1).2.2.2.2
  induction n with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ n ih =>
    intro W hW l
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, F.dim Y (w357546 θ) (W i) ≠ 0 by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hi
    obtain ⟨W', a, b, c⟩ : ∃ W', F.w989219 Y (w357546 θ) W' ∧ W' ⊂ W i ∧ d ≤ F.dim Y (w357546 θ) W' := by
      have h := (n1 _ (hW i)).1.1
      rw [hd] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    have s : ∀ l, F.w989219 Y (w357546 θ) (update W i W' l) ∧ update W i W' l ⊆ W l := fun l => by
      by_cases h : l = i
      · subst h; rw [update_self]; exact ⟨a, b.le⟩
      · rw [update_of_ne h]; exact ⟨hW l, subset_rfl⟩
    obtain ⟨x, x1, w838305⟩ := Set.exists_of_ssubset b
    obtain ⟨τ, m⟩ := (w537607 w097175 hW).2.1
    refine lt_of_le_of_lt (ih _ (fun l => (s l).1) ?_) (((fx.w398042 _ _ _ (fx.w602140 _ _ _ _ _ w524794).1).2.2.2.2 _
      (w537607 w097175 fun l => (s l).1)).2 _ (w537607 w097175 hW) ⟨Set.pi_mono fun l _ => (s l).2, fun u => w838305 (by simpa using u (w215508 m x1) i trivial)⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at l
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, Finset.sum_congr rfl
      (g := fun l => F.dim Y (w357546 θ) (W l)) fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    omega
theorem gen {V : Set P} (hV : F.w989219 Y (w357546 θ) V) {𝒮 : Set (Set P)} (c : 𝒮.Countable) (h : ∀ S ∈ 𝒮, F.v556251 Y (w357546 θ) S) :
    ∃ p ∈ V, ∀ S ∈ 𝒮, p ∈ S → V ⊆ S := by
  have : ∀ S ∈ 𝒮, ∃ t : Set ℂ, t.Countable ∧ ∀ K, t ⊆ K → ∀ p ∈ S, V ⊆ v807956 Y θ K p → V ⊆ S := fun S m => by
    by_cases e : V ⊆ S
    · exact ⟨∅, Set.countable_empty, fun _ _ _ _ _ => e⟩
    obtain ⟨x, x1, w838305⟩ := Set.not_subset.1 e
    obtain ⟨T, t1, rfl⟩ := h S m
    obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f x ≠ 0 := by_contra fun hn => w838305 ⟨w042137 hV.1 x1, fun f a => by_contra fun b => hn ⟨f, a, b⟩⟩
    obtain ⟨k, Q, w087246, -, w105579⟩ := t1 f1
    exact ⟨Set.range fun m => Q.coeff m, Set.countable_range _, fun K u p v w =>
      absurd ((w x1).2 f ⟨k, Q, w087246, fun m => u ⟨m, rfl⟩, w105579⟩ (v.2 f f1)) f2⟩
  choose! t t1 t2 using this
  obtain ⟨p, a, b⟩ := (fx.w508321 _ _ _ _ _ w097175).1 V (⋃ S ∈ 𝒮, t S) hV (c.biUnion t1)
  exact ⟨p, a, fun S m u => t2 S m _ (Set.subset_biUnion_of_mem (u := t) m) p u b⟩
theorem v815322 {V : Set P} (hV : F.w989219 Y (w357546 θ) V) {w : ℕ} (h : ∀ c : Fin (w + 2) → κ, ∃ Q : MvPolynomial (Fin (w + 2)) ℂ,
    Q ≠ 0 ∧ (∃ k, Q.IsHomogeneous k) ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0) : F.dim Y (w357546 θ) V ≤ w := by
  obtain ⟨p, m⟩ := hV.2.1
  obtain ⟨c₀, hc⟩ := ne_iff.1 (w097175.ne p (w042137 hV.1 m))
  rw [(fx.w602140 _ _ _ _ _ w097175).2 V c₀ hV ⟨p, m, hc⟩]
  by_contra hn
  obtain ⟨I, hI⟩ := ((fx.w294458 κ _ (((fx.w227671 _ _ _ _ _ w097175).2 c₀).1 V hV ⟨p, m, hc⟩).1).1 (w + 1)).1 (not_le.1 hn)
  obtain ⟨Q, q0, ⟨k, w087246⟩, w105579⟩ := h (Fin.cons c₀ I)
  obtain ⟨R, -, r⟩ := w228282.w018871.w988558 (P := Q) le_rfl (Fin.cons (α := fun _ => ℂ ⊕ Fin (w + 1)) (.inl 1) .inr)
  have sc : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun i => x i.succ / x 0) R = (x 0)⁻¹ ^ k * eval x Q := fun x z => by
    rw [← w145791 w087246, ← r]
    refine congrArg (eval · Q) (funext fun i => ?_)
    refine Fin.cases (by simp [z]) (fun i => by simp [div_eq_inv_mul]) i
  have w669257 : R = 0 := hI R (by
    rintro _ ⟨T, t, rfl⟩
    exact (eval_rename I _ R).trans ((sc (θ T ∘ Fin.cons c₀ I) t.2).trans (by rw [w105579 T t.1, mul_zero])))
  obtain ⟨x, hx⟩ : ∃ x, eval x (X 0 * Q) ≠ 0 := by_contra fun hn => mul_ne_zero (X_ne_zero 0) q0
    (MvPolynomial.funext fun x => not_not.1 fun z => hn ⟨x, z⟩)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hx
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx.1)) hx.2 ((sc x hx.1).symm.trans (by rw [w669257, map_zero]))
end w837530.w589179

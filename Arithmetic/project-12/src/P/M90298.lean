import P.M29179
import P.M96107

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem w802239 : w875373 (0 : Γ) = 0 := by simp [w875373]
section
variable (S : v895175 2 K F D) (d : S.Dir) {g : F} {Y : Γ}
theorem w692547 (hY : w875373 Y = 0) (h : S.w d g ≤ Y) : S.w579066 g ≤ Y := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  have w279962 : Y ≠ 0 := fun z => n (by simpa [z] using h)
  rw [w159508 (by simpa) w279962] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.w342915]⟩
theorem w016844 (hY : w875373 Y = 0) (h : Y ≤ S.w d g) : Y ≤ S.w579066 g := by
  rcases eq_or_ne Y 0 with rfl | w279962
  · exact zero_le'
  have n : g ≠ 0 := fun z => w279962 (by simpa [z] using h)
  rw [w159508 w279962 (by simpa)] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.w342915]⟩
theorem w871275 (hY : w875373 Y = 0) (h : S.w579066 g < Y) : S.w d g < Y := lt_of_not_ge fun z => h.not_ge (w016844 S d hY z)
theorem w032726 (hY : w875373 Y = 0) (h : S.w579066 g ≤ Y) (h' : 0 ≤ w875373 (S.w d g)) : S.w d g ≤ Y := by
  rcases h.lt_or_eq with c | rfl
  · exact (w871275 S d hY c).le
  rcases eq_or_ne g 0 with rfl | n
  · simp
  exact (w159508 (by simpa) (by simpa)).2 (.inr ⟨S.size _ _, by rwa [S.w342915]⟩)
theorem v387518 (h : w875373 (S.w d g) = 0) : S.w d g = S.w579066 g := le_antisymm (w016844 S d h le_rfl) (w692547 S d h le_rfl)
theorem w044847 (c : K) : S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) := v387518 S d (S.const d c)
theorem w305471 {h : F} (a : S.w579066 (h - g) < S.w579066 g) : S.w d h = S.w d g :=
  (S.w d).map_eq_of_sub_lt (v895175.w101069 S d a)
theorem w937391 (h : ∀ d, 0 ≤ w875373 (S.w d g)) : w875373 (S.w d g) = 0 := w091661 (S.fin g) h (S.sum g).le d
theorem flat (f : S.Dir → F) (hY : w875373 Y = 0) (h1 : ∀ d', S.w579066 (f d' - f d) < S.w579066 (f d)) (h2 : ∀ d', S.w d' (f d') ≤ Y)
    (h3 : S.w d (f d) = Y) (d' : S.Dir) : S.w d' (f d') = Y := by
  have e : S.w579066 (f d) = Y := (v387518 S d (h3 ▸ hY)).symm.trans h3
  have n : f d ≠ 0 := fun z => by simpa [z] using h1 d
  rw [w305471 S d' (h1 d'), v387518 S d' (w937391 S d' fun c => ?_), e]
  have := h2 c
  rw [w305471 S c (h1 c), ← e, w159508 (by simpa) (by simpa), S.size, S.w342915] at this
  exact (this.resolve_left (lt_irrefl _)).2
theorem w963354 : v090508 2 S.w579066 (S.δ d) where
  add g h := by
    rcases max_choice (S.w d g) (S.w d h) with c | c <;> have := (S.ap d).add g h <;> rw [c, ← map_mul] at this <;>
      refine (v895175.w758913 S d this).trans ?_ <;> rw [map_mul]
    exacts [mul_le_mul' le_rfl (le_max_left _ _), mul_le_mul' le_rfl (le_max_right _ _)]
  mul g h := by simpa only [map_mul] using v895175.w758913 S d (h := (2 : ℕ) * (g * h)) (by simpa only [map_mul] using (S.ap d).mul g h)
  prime := by simpa only [map_mul] using v895175.w758913 S d (h := (2 : ℕ) * (2 : ℕ)) (by simpa only [map_mul] using (S.ap d).prime)
theorem w401177 {q : F → F} (h : w702175 (S.w d) (S.δ d) q) : w702175 S.w579066 (S.δ d) q where
  bound g := (v895175.w758913 S d ((h.bound g).trans_eq (map_pow _ _ _).symm)).trans_eq (map_pow _ _ _)
  add x y := by
    rcases max_choice (S.w d x) (S.w d y) with c | c <;> have := h.add x y <;> rw [c, ← map_pow, ← map_mul] at this <;>
      refine (v895175.w758913 S d this).trans ?_ <;> rw [map_mul, map_pow]
    exacts [mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2),
      mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2)]
  mul x y := by
    have := h.mul x y
    rw [← map_mul, ← map_pow, ← map_mul] at this ⊢
    exact v895175.w758913 S d this
theorem w046581 (d' : S.Dir) : ∃ φ, ∀ g, S.w579066 (S.δ d' g - S.δ d g - φ * D g) ≤ S.w579066 2 * S.w579066 g := by
  obtain ⟨φ, h⟩ := S.compat d
  obtain ⟨φ', h'⟩ := S.compat d'
  refine ⟨φ' - φ, fun g => ?_⟩
  have := S.w579066.map_sub_le (h' g) (h g)
  rw [Nat.cast_ofNat] at this
  exact (congrArg S.w579066 (by ring)).trans_le this
end
theorem w748425 (w : Valuation F Γ) {a x y : F} {n : ℕ} (h : w (a * (y - x) ^ n) < w (a * x ^ n)) :
    w (a * y ^ n - a * x ^ n) < w (a * x ^ n) := by
  rw [map_mul, map_mul, map_pow, map_pow] at h
  have a0 : 0 < w a := zero_lt_iff.2 fun z => by simp [z] at h
  have b := lt_of_pow_lt_pow_left₀ n zero_le' (lt_of_mul_lt_mul_left h zero_le')
  have x0 : 0 < w x := zero_le'.trans_lt b
  rw [← mul_sub, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ a0
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y ^ (n + 1) - x ^ (n + 1) = y * (y ^ n - x ^ n) + x ^ n * (y - x) by ring]
    refine w.map_add_lt ?_ ?_
    · rw [pow_succ', map_mul, map_mul, w.map_eq_of_sub_lt b]; exact mul_lt_mul_of_pos_left ih x0
    · rw [pow_succ, map_mul, map_mul]; exact mul_lt_mul_of_pos_left b (by rw [map_pow]; exact pow_pos x0 n)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T)
abbrev w927134 : Type := Σ x, (C.S x).Dir
abbrev W (e : w927134 C) : Valuation F Γ := (C.S e.1).w e.2
abbrev v231836 (e : w927134 C) : F → F := (C.S e.1).δ e.2
abbrev w193074 (e : w927134 C) : Set F := T (v231836 C e) (C.q e.1 e.2)
theorem w809294 {e e' : w927134 C} (he : C.Edge e e') {g : F} (hg : g ∈ w193074 C e) (h : w875373 (W C e g) = 0) :
    W C e' g = W C e g := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  obtain ⟨-, -, l, -, b⟩ := C.edge e e' he
  exact w089301 (by simpa) (by simpa) (by rw [(b g hg).2.1, h]; simp) (by rw [(b g hg).1, h]; simp)
theorem w541793 {e e' : w927134 C} (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : x / y ∈ w193074 C e) :
    W C e x ≤ W C e y ↔ W C e' x ≤ W C e' y := by
  obtain ⟨-, -, _, -, b⟩ := C.edge _ _ he
  have := (b _ h).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem w595864 (c : K) (h : ∀ e, algebraMap K F c ∈ w193074 C e) (x y : C.V) :
    (C.S y).w579066 (algebraMap K F c) = (C.S x).w579066 (algebraMap K F c) :=
  C.w946033 (fun y => (C.S y).w579066 (algebraMap K F c) = (C.S x).w579066 (algebraMap K F c)) (fun e e' he b => by
    rw [← b, ← w044847 _ e.2, ← w044847 _ e'.2]; exact w809294 C he (h e) ((C.S e.1).const _ _)) rfl y
theorem w416507 (f : w927134 C → F) {Y : Γ} (w279962 : Y ≠ 0) (hY : w875373 Y = 0) (hT : ∀ e, f e = 0 ∨ f e ∈ w193074 C e)
    (hE : ∀ e e', C.Edge e e' → f e' = f e)
    (hC : ∀ x d d', Y < (C.S x).w579066 (f ⟨x, d⟩) → (C.S x).w579066 (f ⟨x, d'⟩ - f ⟨x, d⟩) < (C.S x).w579066 (f ⟨x, d⟩))
    (hN : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (W C e (f e))) :
    (∀ e, W C e (f e) ≤ Y) ∨ ∀ e, Y < W C e (f e) ∧ w875373 (W C e (f e)) = 0 := by
  have key : ∀ e : w927134 C, f e ≠ 0 → (Y < (C.S e.1).w579066 (f e) ↔ w553964 Y < w553964 (W C e (f e))) := fun e n => by
    rw [w589295 w279962 (by simpa), (C.S e.1).size, hY, (C.S e.1).w342915]; simp
  have ev : ∀ e e', C.Edge e e' → W C e (f e) ≠ 0 → W C e' (f e') ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      w553964 (W C e' (f e')) = w553964 (W C e (f e)) - l * w875373 (W C e (f e)) := fun e e' he n => by
    rw [hE e e' he]; exact C.w266572 he ((hT e).resolve_left (by simpa using n)) n
  by_cases h : ∃ e : w927134 C, Y < (C.S e.1).w579066 (f e)
  · obtain ⟨e0, h⟩ := h
    have n0 : f e0 ≠ 0 := fun z => by simp [z] at h
    obtain ⟨Z, -, w970999, w512847⟩ := C.max (fun e => W C e (f e)) (fun r => w553964 Y < r) (fun _ _ => lt_of_lt_of_le)
      (fun x d n b => by
        have n' : f ⟨x, d⟩ ≠ 0 := by simpa using n
        have c := fun d' => w305471 (C.S x) d' (hC x d d' ((key ⟨x, d⟩ n').2 b))
        refine ⟨fun d' => ⟨(c d').trans_ne (by simpa), ?_⟩, fun z d' => ?_⟩
        · exact (congrArg w553964 (c d')).trans (((C.S x).size _ _).trans ((C.S x).size _ _).symm)
        · exact (congrArg w875373 (c d')).trans (w937391 _ _ fun d'' => (z d'').trans_eq (congrArg w875373 (c d''))))
      ev hN (e0 := e0) (by simpa using n0) ((key e0 n0).1 h)
    refine Or.inr fun e => ⟨?_, (congrArg w875373 (w512847 e)).trans w970999⟩
    exact (lt_of_not_ge fun z => h.not_ge (w692547 _ _ hY z)).trans_eq ((w512847 e0).trans (w512847 e).symm)
  · refine Or.inl fun e => le_of_not_gt fun z => ?_
    have n : W C e (f e) ≠ 0 := (zero_le'.trans_lt z).ne'
    have b : ¬ 0 ≤ w875373 (W C e (f e)) := fun c => z.not_ge (w032726 _ _ hY (le_of_not_gt fun c' => h ⟨e, c'⟩) c)
    obtain ⟨e', he⟩ := (hN e).resolve_right b
    obtain ⟨n', l, w702372, hl⟩ := ev e e' he n
    refine h ⟨e', (key e' (by simpa using n')).2 ?_⟩
    have w747348 : w553964 Y ≤ w553964 (W C e (f e)) := ((w589295 w279962 n).1 z).elim le_of_lt fun c => c.1.le
    have w583709 : ((w875373 (W C e (f e)) : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.1 b
    nlinarith
structure w166840 (w236842 : C.V → Prop) (A : w927134 C → Prop) : Prop where
  edge : ∀ e e', C.Edge e e' → A e → A e'
  inner : ∀ x, ¬ w236842 x → ∀ d d', A ⟨x, d⟩ → A ⟨x, d'⟩
  ex : ∃ e : w927134 C, w236842 e.1
variable {C} {w236842 : C.V → Prop} {A : w927134 C → Prop} (R : w166840 C w236842 A) (f : (F → F) → F) {Y : Γ} (w279962 : Y ≠ 0)
  (hY : w875373 Y = 0) (hT : ∀ e, f (v231836 C e) ∈ w193074 C e)
include R hY hT
include w279962 in
theorem w166840.le (hC : ∀ x, ¬ w236842 x → ∀ d d', A ⟨x, d⟩ → Y < (C.S x).w579066 (f ((C.S x).δ d)) →
      (C.S x).w579066 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).w579066 (f ((C.S x).δ d)))
    (hB : ∀ e : w927134 C, w236842 e.1 → A e → (C.S e.1).w579066 (f (v231836 C e)) ≤ Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (W C e (f (v231836 C e)))) (e : w927134 C) (h : A e) :
    W C e (f (v231836 C e)) ≤ Y := by
  have b : ∀ e : w927134 C, w236842 e.1 → (C.S e.1).w579066 (if A e then f (v231836 C e) else 0) ≤ Y := fun e c => by
    split_ifs with z
    exacts [hB e c z, by simp]
  rcases w416507 C (fun e => if A e then f (v231836 C e) else 0) w279962 hY
    (fun e => (Classical.em (A e)).elim (fun z => Or.inr (by rw [if_pos z]; exact hT e)) fun z => Or.inl (if_neg z))
    (fun e e' he => if_congr ⟨R.edge _ _ (C.symm _ _ he), R.edge _ _ he⟩ (congrArg f (C.edge _ _ he).1.symm) rfl)
    (fun x d d' c => by
      have nb : ¬ w236842 x := fun z => c.not_ge (b ⟨x, d⟩ z)
      have a : A ⟨x, d⟩ := by_contra fun z => by simp [z] at c
      simp only [if_pos a, if_pos (R.inner x nb d d' a)] at c ⊢
      exact hC x nb d d' a c)
    (fun e => (Classical.em (A e)).elim (fun z => by simp only [if_pos z]; exact hN e z) fun z => Or.inr (by simp [z, w802239]))
    with c | c
  · simpa only [if_pos h] using c e
  · obtain ⟨e0, h0⟩ := R.ex
    exact ((c e0).1.not_ge ((v387518 _ _ (c e0).2).trans_le (b e0 h0))).elim
theorem w166840.top (hC : ∀ x, ¬ w236842 x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).w579066 (f ((C.S x).δ d)) →
      (C.S x).w579066 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).w579066 (f ((C.S x).δ d)))
    (h : ∀ e, A e → W C e (f (v231836 C e)) ≤ Y) : w166840 C w236842 fun e => A e ∧ W C e (f (v231836 C e)) = Y where
  edge e e' he a := ⟨R.edge _ _ he a.1, (congrArg (fun δ => W C e' (f δ)) (C.edge _ _ he).1.symm).trans
    ((w809294 C he (hT e) ((congrArg w875373 a.2).trans hY)).trans a.2)⟩
  inner x nb d d' a := ⟨R.inner x nb d d' a.1, flat (C.S x) d (fun d => f ((C.S x).δ d)) hY
    (fun d' => hC x nb d d' a.1 (w016844 _ d hY a.2.ge)) (fun d' => h ⟨x, d'⟩ (R.inner x nb d d' a.1)) a.2 d'⟩
  ex := R.ex
omit hY hT in
theorem w166840.w756910 {e : w927134 C} (h : A e) : ∃ e', w236842 e'.1 ∧ A e' := by
  by_contra c
  have nb : ∀ e', A e' → ¬ w236842 e'.1 := fun e' a z => c ⟨e', z, a⟩
  obtain ⟨e0, h0⟩ := R.ex
  obtain ⟨d, a⟩ := C.w946033 (fun x => ∃ d, A ⟨x, d⟩) (fun e e' he ⟨d, a⟩ =>
    ⟨e'.2, R.edge _ _ he (R.inner _ (nb _ a) d e.2 a)⟩) (x := e.1) ⟨e.2, h⟩ e0.1
  exact nb _ a h0

end w439130.w165290

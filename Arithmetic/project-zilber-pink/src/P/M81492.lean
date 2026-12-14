module
public import P.M01690
public import P.M81211

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w270500
open MvPolynomial w548559

section w305471
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ}
  {a a' b b' : WittVector p S}

structure w623087 (Φ : w548559.w560912 S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : w265716 Φ 0 m b
  diff : w265716 Φ (-1) m (a - b)

theorem w623087.left (hm : Monotone Φ.F) (h : w623087 Φ m a b) : w265716 Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem w623087.v121055 (h : w623087 Φ m a b) (h' : w623087 Φ m a' b') : w623087 Φ m (a - a') (b - b') :=
  ⟨by convert h.base.add h'.base.v480196 using 1; abel,
    by convert h.diff.add h'.diff.v480196 using 1; abel⟩

theorem w623087.mul (hm : Monotone Φ.F) (h : w623087 Φ m a b) (h' : w623087 Φ m a' b') :
    w623087 Φ m (a * a') (b * b') :=
  ⟨(h.base.mul h'.base).v712382 (by norm_num), by
    rw [show a * a' - b * b' = (a - b) * a' + b * (a' - b') by ring1]
    exact ((h.diff.mul (h'.left hm)).add (h.base.mul h'.diff)).v712382 (by norm_num)⟩

theorem w623087.pow (hm : Monotone Φ.F) (h : w623087 Φ m a b) (e : ℕ) : w623087 Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using w265716.v122109, by simpa using w265716.v665726⟩
  | succ e ih => simpa only [pow_succ] using ih.mul hm h

end w305471

def v477196 (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def w085426 : Fin 2 → Fin 7 := ![0, 1]

theorem w854379 (v k : Fin 3) : v477196 v k ≠ 6 := by revert v k; decide

theorem w241513 (k : Fin 2) : w085426 k ≠ 6 := by revert k; decide

theorem w418514 (v k : Fin 3) : v477196 v k ∈ v122109 := by revert v k; decide

theorem w320932 (k : Fin 2) : w085426 k ∈ v122109 := by revert k; decide

theorem w850025 {n : ℕ} {l : Fin 7} (h : l ≠ 6) : w949607 n l = n := by simp [w949607, h]

theorem w504630 (m : ℕ) (l : Fin 7) : w949607 (m + 1) l ≤ m + 1 := by unfold w949607; split_ifs <;> omega

theorem w366895 (n : ℕ) (v k : Fin 3) : w158898 3 n k = w949607 n (v477196 v k) :=
  (w850025 (w854379 v k)).symm

theorem w571483 (n : ℕ) (k : Fin 2) : w158898 2 n k = w949607 n (w085426 k) := (w850025 (w241513 k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def v756376 (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (v477196 v i)) (w085426 k)

private theorem w751232 (z : Fin 3 → A) (i : Fin 3) : sig v e z (v477196 v i) = z i := by
  fin_cases v <;> fin_cases i <;> rfl

theorem w038745 (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (w085426 k)) = sig v e (fun i => f (z i)) (w085426 k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, w085426]

theorem w331825 (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) :
    f (v756376 v e w k) = v756376 v e (fun l => f (w l)) k := w038745 v e f _ k

theorem w033422 (z : Fin 3 → A) (k : Fin 2) : v756376 v e (sig v e z) k = sig v e z (w085426 k) := by
  simp only [v756376, w751232]

end ring

section w392085
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ} (v : Fin 3)
  (e : ℕ)

theorem w359811 (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, w265716 Φ 1 m (z i))
    (k : Fin 2) : w265716 Φ (e + 1 : ℕ) m (sig v e z (w085426 k)) := by
  have h0 : w265716 Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : w265716 Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).v712382 (by simp)
  have h2 : w265716 Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]; exact h1.add h0.v480196
  fin_cases v <;> fin_cases k <;> first | exact h0 | exact h1 | exact h2

theorem w600983 (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S}
    (hz : ∀ i, w623087 Φ m (z i) (z' i)) (k : Fin 2) :
    w623087 Φ m (sig v e z (w085426 k)) (sig v e z' (w085426 k)) := by
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  fin_cases v <;> fin_cases k <;> first | exact hz 0 | exact h1 | exact h1.v121055 (hz 0)

end w392085

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def v066965 : w300491 p (Fin 2) (v129527 K (w949607 (m + 1))) :=
  fun k => w317477 p (w949607 (m + 1)) K (w085426 k) - v756376 v e (w317477 p (w949607 (m + 1)) K) k

variable (K m) in
def w957165 : v129527 K (w158898 3 (m + 1)) →ₐ[K] v129527 K (w949607 (m + 1)) := rename (w405203 (v477196 v) (w366895 (m + 1) v))

theorem w818091 (Q : v129527 K (w158898 2 (m + 1))) :
    w957165 K m v (ev K _ (w296434 p K m v e) Q) = ev K _ (v756376 v e (w317477 p (w949607 (m + 1)) K)) Q := by
  refine (w968919 _ _ Q).trans (congrArg (ev K _ · Q) (funext fun k => ?_))
  have hk : w296434 p K m v e k = sig v e (w317477 p (w158898 3 (m + 1)) K) (w085426 k) := by fin_cases k <;> rfl
  rw [w300491.map, hk, w038745]
  exact congrArg (sig v e · (w085426 k)) (funext (w023259 (w366895 (m + 1) v)))

theorem w753978 {l : Fin 7} (hl : l ≠ 6) :
    w265716 (w100584 p (w949607 (m + 1)) K (m + 1) Finset.univ) 1 m (w317477 p (w949607 (m + 1)) K l) := by
  simpa [w850025 hl] using w278581 (p := p) (K := K) (dep := w949607 (m + 1)) (n := m + 1)
    Finset.univ l m

theorem w184302 (k : Fin 2) : w265716 (w100584 p (w949607 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (v756376 v e (w317477 p (w949607 (m + 1)) K) k) :=
  w359811 v e w994173 (fun i => w753978 (w854379 v i)) k

theorem w011833 (k : Fin 2) :
    w265716 (w100584 p (w949607 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (v066965 p K m v e k) := by
  show w265716 _ _ m (w317477 p (w949607 (m + 1)) K (w085426 k) - v756376 v e (w317477 p (w949607 (m + 1)) K) k)
  rw [sub_eq_add_neg]
  exact ((w753978 (w241513 k)).mono w994173 (by omega)).add (w184302 v e k).v480196

theorem w730022 (y : w300491 p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ v122109) :
    w623087 (w039200 (w949607 (m + 1)) K (m + 1) v122109 y) m (w317477 p (w949607 (m + 1)) K l)
      (w300491.map (C : K →+* v129527 K (w949607 (m + 1))) y l) where
  base j _ := by simpa [w300491.map] using w850413 y ((y l).coeff j)
  diff := by
    have hd : w949607 (m + 1) l = m + 1 := w850025 hl
    simpa [hl', hd] using w651624 (dep := w949607 (m + 1)) (n := m + 1) v122109 y l (m := m)
      (by rw [hd]; omega)

theorem w018192 (z : Fin 3 → ℤ) (k : Fin 2) :
    w265716 (w039200 (w949607 (m + 1)) K (m + 1) v122109 (w664217 p K (sig v e z))) (-1) m (v066965 p K m v e k) := by
  have h := (w730022 (m := m) (w664217 p K (sig v e z)) (w241513 k) (w320932 k)).v121055
    (w600983 v e (w543727 _) (fun i => w730022 (m := m) _ (w854379 v i) (w418514 v i)) k)
  have h0 := w038745 v e (Int.castRingHom (WittVector p (v129527 K (w949607 (m + 1))))) z k
  simp only [w300491.w117707, w664217, w751232, eq_intCast] at h h0
  simp only [h0, sub_self] at h
  have hd := h.diff
  rwa [sub_zero] at hd

theorem w547556 (P : v129527 K (w158898 2 (m + 1))) :
    ev K _ (fun k => w317477 p (w949607 (m + 1)) K (w085426 k)) P = ∑ I ∈ (w073250 p _ K P).support,
      w957165 K m v (ev K _ (w296434 p K m v e) (D p K I P)) * ev K _ (v066965 p K m v e) (monomial I 1) := by
  rw [show (fun k => w317477 p (w949607 (m + 1)) K (w085426 k)) = v756376 v e (w317477 p _ K) + v066965 p K m v e from
    funext fun k => (add_sub_cancel _ _).symm, v393700 _ _ P subset_rfl]
  simp only [w818091]

theorem w107266 {P : v129527 K (w158898 2 (m + 1))} {δ : ℝ} (hδ : P ∈ w271546 p _ K 1 δ)
    (I : v174850 (w158898 2 (m + 1))) :
    w957165 K m v (ev K _ (w296434 p K m v e) (D p K I P)) * ev K _ (v066965 p K m v e) (monomial I 1) ∈
      w271546 p (w949607 (m + 1)) K 1 ((e + 1) * δ) := by
  have hI : (monomial I 1 : v129527 K (w158898 2 (m + 1))) ∈ w271546 p _ K 1 (v957260 p 1 I) :=
    w606670.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  rw [w818091]
  convert w294710 (w435199 (w504630 m) (w184302 v e) (w780248 I hδ))
    (w435199 (w504630 m) (w011833 v e) hI) using 2
  push_cast; ring1

theorem w183187 (z : Fin 3 → ℤ) {θ : ℝ} {I : v174850 (w158898 2 (m + 1))} (hI : θ < v957260 p 1 I) :
    ev K _ (v066965 p K m v e) (monomial I 1) ∈ w084218 _ K (w664217 p K (sig v e z)) (w502878 v122109) θ :=
  w778541 (w368468 (w504630 m) (w018192 v e z) I) hI

end w357961.w560388.w846893.w270500

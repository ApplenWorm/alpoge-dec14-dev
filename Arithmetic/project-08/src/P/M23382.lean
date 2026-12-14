module
public import P.M81384
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w897473.w572141
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section w057328
variable {F : Type} [Field F] [NumberField F]

def w682051 (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  w543036 p (G^[k] g) (G^[k] g * (1 + H))

def w890141 (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (A : F[X][X]) : Prop :=
  w356511 A (G^[k] g) (G^[k] g) (G^[k] g * (1 + H))

variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

theorem w083696 (hH : 0 ≤ H) {p : F[X]} {D k X : ℕ} {c : ℝ} (h : w543036 p D c)
    (hD : D ≤ G^[k] g) (hX : X ≤ G^[k] g) (hc : c ≤ X * (1 + H)) : w682051 G g k H p :=
  w430477 h hD (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by linarith)))

theorem w051525 (hH : 0 ≤ H) {A : F[X][X]} {w157196 w063846 k X : ℕ} {c : ℝ}
    (h : w356511 A w157196 w063846 c) (w215061 : w157196 ≤ G^[k] g) (w378312 : w063846 ≤ G^[k] g) (hX : X ≤ G^[k] g)
    (hc : c ≤ X * (1 + H)) : w890141 G g k H A :=
  ⟨h.1.trans w215061, fun i => w083696 hH (h.2 i) w378312 hX hc⟩

theorem w135145 (hG : w767388 G) (hH : 0 ≤ H) {p : F[X]} {k k' : ℕ}
    (h : w682051 G g k H p) (hk : k ≤ k') : w682051 G g k' H p :=
  w083696 hH h (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem w257113 (hG : w767388 G) (hH : 0 ≤ H) {A : F[X][X]} {k k' : ℕ}
    (h : w890141 G g k H A) (hk : k ≤ k') : w890141 G g k' H A :=
  w051525 hH h (hG.up le_rfl hk) (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem w379616 (hG : w767388 G) {k x : ℕ} (hx : x ≤ G^[k] g) : x + 1 ≤ G^[k + 1] g :=
  le_trans (by simp) (hG.w738684 (i := k) (b := g) (x := x + 1) (y := 1) (by omega)
    (by omega))

theorem w296274 (hG : w767388 G) {k x : ℕ} (hx : x ≤ G^[k] g) :
    2 * x + 4 ≤ G^[k + 1] g :=
  le_trans (by nlinarith) (hG.w738684 (i := k) (b := g) (x := x + 2) (y := 2) (by omega)
    (by omega))

theorem w429542 (hG : w767388 G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : w682051 G g k H p) (hq : w682051 G g k H q) : w682051 G g (k + 1) H (p - q) := by
  refine w083696 hH (w463317 hp hq) (hG.up le_rfl (by omega))
    (w296274 hG le_rfl) ?_
  push_cast
  nlinarith

theorem w174671 (hG : w767388 G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : w682051 G g k H p) (hq : w682051 G g k H q) : w682051 G g (k + 2) H (p * q) := by
  have h1 := w296274 hG (g := g) (k := k) le_rfl
  have h2 := w379616 hG (g := g) (k := k) le_rfl
  refine w083696 hH (w758510 hp hq) ?_ (hG.v904578 h1 h2) ?_
  · exact hG.up (hG.v707039 le_rfl le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem w315167 (hG : w767388 G) (hH : 0 ≤ H) {p : F[X]} {k n : ℕ}
    (hn : n ≤ G^[k] g) (hp : w682051 G g k H p) : w682051 G g (k + 1) H ((n : F[X]) * p) := by
  refine w083696 hH (w721317 n hp) (hG.up le_rfl (by omega)) (hG.v707039 le_rfl hn) ?_
  push_cast
  nlinarith

theorem w242771 (hG : w767388 G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι)
    (f : ι → F[X][X]) {k : ℕ} (hs : s.card ≤ G^[k] g)
    (h : ∀ i ∈ s, w890141 G g k H (f i)) :
    w890141 G g (k + 2) H (∑ i ∈ s, f i) := by
  refine w051525 hH (w349596 s f h) (hG.up le_rfl (by omega)) (hG.up le_rfl (by omega))
    (hG.v904578 (hG.up hs (Nat.le_succ k)) (w379616 hG le_rfl)) ?_
  push_cast
  have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
  calc (s.card : ℝ) * ((G^[k] g : ℕ) * (1 + H) + 1)
      ≤ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = s.card * ((G^[k] g : ℕ) + 1) * (1 + H) := by ring

theorem w078446 (hG : w767388 G) {k c : ℕ} (hc : c ≤ 1000) : c ≤ G^[k + 2] g := by
  have h := hG.w397981 (G^[k] g)
  rw [← Function.iterate_add_apply, Nat.add_comm 2 k] at h
  omega

theorem w161010 (hG : w767388 G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X])
    {k : ℕ} (hs : s.card ≤ G^[k] g) (h : ∀ i ∈ s, w682051 G g k H (f i)) :
    w682051 G g (k + 3) H (∏ i ∈ s, f i) := by
  have h1 := w296274 hG (g := g) (k := k) le_rfl
  have h2 := w379616 hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ s.card ≤ G^[k + 2] g := hG.v049081 h1 (hG.up hs (by omega))
  refine w083696 hH (w525568 s f (by positivity) h) ?_
    (hG.v904578 hp (hG.up h2 (by omega))) ?_
  · exact hG.up (hG.v904578 hs le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ s.card := by positivity
    push_cast
    have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
    calc (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * ((G^[k] g : ℕ) * (1 + H) + 1)
        ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
          mul_le_mul_of_nonneg_left this hq
      _ = _ := by ring

theorem w374166 (hG : w767388 G) (hH : 0 ≤ H) {k r : ℕ} (hr : r ≤ G^[k] g) :
    r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) ≤ G^[k + 5] g ∧
      (r.factorial : ℝ) *
          ((2 * (G^[k] g : ℕ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1) ≤
        ((r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
  have h1 := w296274 hG (g := g) (k := k) le_rfl
  have h2 := w379616 hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ r ≤ G^[k + 2] g := hG.v049081 h1 (hG.up hr (by omega))
  have h3 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) ≤ G^[k + 3] g :=
    hG.v904578 hp (hG.up h2 (by omega))
  have h4 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1 ≤ G^[k + 4] g :=
    hG.v707039 h3 (hG.up (w078446 hG (k := k) (by norm_num)) (by omega))
  refine ⟨hG.v904578 (hG.up (hG.v435866 hr) (by omega)) h4, ?_⟩
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ r := by positivity
  have hf : (0 : ℝ) ≤ r.factorial := Nat.cast_nonneg _
  push_cast
  have : (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1 ≤
      ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg hq hH, mul_nonneg (mul_nonneg hq h0) hH]
  calc (r.factorial : ℝ) *
        ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ r.factorial *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this hf
    _ = _ := by ring

theorem w670305 (hG : w767388 G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, w682051 G g k H (M i j)) :
    w682051 G g (k + 5) H M.det := by
  obtain ⟨hb, hc⟩ := w374166 hG hH (g := g) hr
  exact w083696 hH (w663118 M (by positivity) h)
    (hG.up (hG.v904578 hr le_rfl) (by omega)) hb hc

theorem w804892 (hG : w767388 G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, w682051 G g k H (M i j))
    (i j : Fin r) : w682051 G g (k + 5) H (M.adjugate i j) := by
  obtain ⟨hb, hc⟩ := w374166 hG hH (g := g) hr
  exact w083696 hH (w615663 M (by positivity) h i j)
    (hG.up (hG.v904578 hr le_rfl) (by omega)) hb hc

theorem w514206 (hG : w767388 G) (hH : 0 ≤ H) {A B : F[X][X]} {k : ℕ}
    (hA : w890141 G g k H A) (hB : w890141 G g k H B) : w890141 G g (k + 4) H (A * B) := by
  have h1 := w296274 hG (g := g) (k := k) le_rfl
  have h2 := w379616 hG (g := g) (k := k) le_rfl
  have h3 : (2 * G^[k] g + 4) * (G^[k] g + 1) + 1 ≤ G^[k + 3] g :=
    hG.v707039 (hG.up (hG.v904578 h1 h2) (by omega)) (w078446 hG (by norm_num))
  have hd : G^[k] g + G^[k] g ≤ G^[k + 4] g := hG.up (hG.v707039 le_rfl le_rfl) (by omega)
  refine w051525 hH (w562583 hA hB) hd hd
    (hG.v904578 (hG.up h1 (by omega)) h3) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  have e1 : ((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1 ≤ 2 * (G^[k] g : ℕ) + 4 := by linarith
  have e2 : (((G^[k] g : ℕ) : ℝ) + 1) *
      ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1
      ≤ ((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1) *
        ((((G^[k] g : ℕ) : ℝ) + 1) *
          ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

theorem w029194 (hG : w767388 G) (hH : 0 ≤ H) {p : F[X]} {A : F[X][X]} {k : ℕ}
    (hp : w682051 G g k H p) (hA : w890141 G g k H A) : w890141 G g (k + 2) H (C p * A) := by
  have h1 := w296274 hG (g := g) (k := k) le_rfl
  have h2 := w379616 hG (g := g) (k := k) le_rfl
  refine w051525 hH (w925102 hp hA) (hG.up le_rfl (by omega))
    (hG.up (hG.v707039 le_rfl le_rfl) (by omega)) (hG.v904578 h1 h2) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem w197827 (hG : w767388 G) (hH : 0 ≤ H) {P A : F[X][X]} {k : ℕ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (w795580 : w027929 P g) (hP : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (hA : w890141 G g k H A) : w682051 G g (k + 7) H (w795041 P A) := by
  have hg : g ≤ G^[k] g := hG.w016201 k g
  have hnk : P.natDegree ≤ G^[k] g := w795580.1.trans hg
  have h := w808445 hm hn w795580 hP hH hA
  set N := G^[k] g with hN
  set n := P.natDegree with hn'
  have a1 : n + 1 ≤ G^[k + 3] g := hG.up (w379616 hG hnk) (by omega)
  have a2 : N + 2 ≤ G^[k + 3] g := hG.up ((by omega : N + 2 ≤ 2 * N + 4).trans
    (w296274 hG (g := g) (k := k) le_rfl)) (by omega)
  have a3 : (n + N) * g + 2 ≤ G^[k + 3] g :=
    hG.v707039 (hG.v904578 (hG.v707039 hnk le_rfl) (hG.up hg (by omega)))
      (w078446 hG (k := k) (c := 2) (by norm_num))
  have w560602 : (2 * g + 6) ^ (n + N) ≤ G^[k + 3] g := by
    have w747348 : 2 * g + 6 ≤ G^[k + 2] g := (by omega : 2 * g + 6 ≤ 2 * (N + 1) + 4).trans
      (w296274 hG (w379616 hG le_rfl))
    exact hG.v049081 w747348 (hG.up (hG.v707039 hnk le_rfl) (by omega))
  have hX : (n + 1) * (N + 2) * ((n + N) * g + 2) * (2 * g + 6) ^ (n + N) * (N + 2) ≤
      G^[k + 7] g :=
    hG.v904578 (hG.v904578 (hG.v904578 (hG.v904578 a1 a2) (hG.up a3 (by omega)))
      (hG.up w560602 (by omega))) (hG.up a2 (by omega))
  refine w083696 hH h ?_ hX ?_
  · exact hG.up (hG.v707039 (hG.up le_rfl (by omega)) (hG.v904578 (hG.v707039 hnk le_rfl)
      (hG.up hg (by omega)))) (by omega)
  · have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hc : (N : ℝ) * (1 + H) + H + 2 ≤ ((N : ℝ) + 2) * (1 + H) := by nlinarith
    have hq : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
        (2 * (g : ℝ) + 6) ^ (n + N) := by positivity
    calc ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          ((N : ℝ) * (1 + H) + H + 2)
        ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          (((N : ℝ) + 2) * (1 + H)) := mul_le_mul_of_nonneg_left hc hq
      _ = _ := by push_cast; ring

theorem w830631 (hG : w767388 G) (hH : 0 ≤ H) {D N Q : F[X]} {k : ℕ} (hD0 : D ≠ 0)
    (hD : w682051 G g k H D) (hN : ∀ j, ht (N.coeff j) ≤ G^[k] g * (1 + H))
    (hQ : Q.natDegree ≤ G^[k] g) (w655617 : D * Q = N) : w682051 G g (k + 5) H Q := by
  have h := w378671 hD0 hD.2 hN hQ w655617
  set M := G^[k] g with hM
  have a1 : (M + 1) * (M + 1) ≤ G^[k + 2] g :=
    hG.v904578 (w379616 hG le_rfl) (w379616 hG le_rfl)
  have a2 : M + (M + 1) * (M + 1) + 1 ≤ G^[k + 4] g :=
    hG.v707039 (hG.v707039 (hG.up le_rfl (by omega)) a1) (w078446 hG (k := k + 1) (by norm_num))
  have hX : 2 ^ M * (M + (M + 1) * (M + 1) + 1) ≤ G^[k + 5] g :=
    hG.v904578 (hG.up (hG.w089393 (le_rfl : M ≤ G^[k] g)) (by omega)) a2
  refine w083696 hH h (hG.up le_rfl (by omega)) hX ?_
  have h0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hc : (M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1 ≤
      ((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (2 : ℝ) ^ M * ((M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1)
      ≤ 2 ^ M * (((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by push_cast; ring

end w057328

end w387988.w897473.w572141

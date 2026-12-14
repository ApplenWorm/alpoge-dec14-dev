module

public import P.M95223

@[expose] public section

open Set Filter Topology

namespace w357961

namespace w596697

theorem w773965 {P : ℕ → Type} (G : ∀ n, w615083 (P n)) (o : ∀ n, P n) (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : w615083 Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.w281695 p q r) = (G n).w281695 (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd : ∀ p q : Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b + b', fun n => ((G n).w707229 _ (o n) _).trans (add_le_add ((G n).v866139 _ _ ▸ hb n) (hb' n))⟩
  obtain ⟨F, hF, -⟩ := v412880.w326539 𝒰 (fun n => (G n).v663963 fun q : Q => q.1 n) fun p q =>
    (bdd p q).imp fun b hb => .of_forall fun n => by rw [v412880.w153851]; exact hb n
  have lim : ∀ p q : Q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa only [v412880.w153851] using v412880.w229311 hF p q
  have w462494 : ∀ p q : Q, ∀ r ∈ Icc (0 : ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).w281695 (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b + b', fun n => ((G n).w707229 _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [((G n).w765257 _ _ r hr).1]
      exact (mul_le_of_le_one_left ((G n).w147118 _ _) hr.2).trans (hb' n)
  let w281695 : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).w281695 (p.1 n) (q.1 n) r, w462494 p q r hr⟩ else p
  have w702938 : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (w281695 p q r).1 n = (G n).w281695 (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [w281695, dite_eq_left hr]
  refine ⟨Q, ⟨F, w281695, fun p q r hr => ⟨?_, ?_⟩⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, w702938, lim⟩
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul r).congr fun n => ?_)
    rw [w702938 n p q r hr, ((G n).w765257 _ _ r hr).1]
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul (1 - r)).congr fun n => ?_)
    rw [w702938 n p q r hr, ((G n).w765257 _ _ r hr).2]

variable {Λ P : Type} {pos : Λ → v297605} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def w348245 (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem w306305 (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : w348245 R t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩

theorem w018132 (hR : 0 < R) (s t : ℝ) : (w348245 R s - w348245 R t) * (2 * R) = s - t := by
  unfold w348245; field_simp; ring

theorem w570694 (hR : 0 < R) : w348245 R R = 1 := by
  unfold w348245; field_simp; ring

theorem w421740 : w348245 R (-R) = 0 := by simp [w348245]

theorem v758105 (hR : 0 < R) (a b : v297605) :
    dist a b ^ 2 = (2 * R) ^ 2 * ((w348245 R (a 0) - w348245 R (b 0)) ^ 2 + (w348245 R (a 1) - w348245 R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← w018132 hR (a 0),
    ← w018132 hR (a 1)]
  ring

noncomputable def v054334 (G : w615083 P) (k : Bool → Bool → P) (R : ℝ) (a : v297605) : P :=
  w232456 G (k false false) (k true false) (k true true) (k false true) (w348245 R (a 0)) (w348245 R (a 1))

def w199237 (pos : Λ → v297605) (c : Bool → Bool → Λ) (G : w615083 P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem w669583 {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0 : (if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1 : (if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith

theorem w199237.v394629 {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι) (i j : Bool) {p : Λ} (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := w669583 hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he

theorem w113631 (i j : Bool) (a : v297605) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 * (((if i then 1 else 0) - w348245 R (a 0)) ^ 2 + ((if j then 1 else 0) - w348245 R (a 1)) ^ 2) := by
  rw [v758105 hR, hc]
  cases i <;> cases j <;> simp [w570694 hR, w421740]

theorem w199237.v992182 {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι) {i j i' j' : Bool} (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.v394629 hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := w669583 hR hc he
    cases i <;> cases j <;> rfl
  · rw [w113631 hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [w570694 hR, w421740] at hij ⊢

theorem w199237.w088946 {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι) {a a' : v297605} (ha : ∀ i, |a i| ≤ R)
    (ha' : ∀ i, |a' i| ≤ R) :
    G.d (v054334 G (fun i j => ι (c i j)) R a) (v054334 G (fun i j => ι (c i j)) R a') ≤ |a 0 - a' 0| + |a 1 - a' 1| := by
  refine (w681369 (L := 2 * R) (h.v992182 hR hc (by simp)) (h.v992182 hR hc (by simp)) (h.v992182 hR hc (by simp))
    (h.v992182 hR hc (by simp)) (w306305 hR (ha 0)) (w306305 hR (ha 1)) (w306305 hR (ha' 0))
    (w306305 hR (ha' 1))).trans_eq ?_
  rw [← w018132 hR (a 0), ← w018132 hR (a 1), abs_mul _ (2 * R), abs_mul _ (2 * R),
    abs_of_pos (show 0 < 2 * R by positivity)]

theorem w199237.w198103 {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)))
    {a : v297605} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (v054334 G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq : v036033 G.tov412880 (2 * R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    w398231 _ (h.v992182 hR hc (by simp)) (h.v992182 hR hc (by simp)) (h.v992182 hR hc (by simp))
      (h.v992182 hR hc (by simp)) (by rw [G.v866139 (ι (c false false))]; linarith)
  have w305471 : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 *
      (((if i then 1 else 0) - w348245 R (pos p 0)) ^ 2 + ((if j then 1 else 0) - w348245 R (pos p 1)) ^ 2) := fun i j => by
    by_cases he : p = c (!i) (!j)
    · have diag : G.d (ι (c i j)) (ι (c (!i) (!j))) ^ 2 = 2 * (2 * R) ^ 2 := by
        cases i <;> cases j
        exacts [sq.ac, G.v866139 _ _ ▸ sq.w236842, sq.w236842, G.v866139 _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [w570694 hR, w421740] <;> linarith
    · rw [← w113631 hR hc]
      exact pow_le_pow_left₀ (G.w147118 _ _) (h.v394629 hR hc i j he) 2
  refine (sq_eq_sq₀ (G.w147118 _ _) dist_nonneg).1 ?_
  rw [v758105 hR]
  exact sq.w786596 ⟨by simpa using w305471 false false, by simpa using w305471 true false, by simpa using w305471 true true,
    by simpa using w305471 false true⟩ (w306305 hR (hp 0)) (w306305 hR (hp 1)) (w306305 hR (ha 0)) (w306305 hR (ha 1))

theorem w199237.bound {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases he : p = c true true
  · have := G.w707229 (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.v992182 hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.v992182 hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.v394629 hR hc false false he]

theorem w065132 {P : ℕ → Type} (G : ∀ n, w615083 (P n)) (ι : ∀ n, Λ → P n) (h : ∀ n, w199237 pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) + (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : v297605} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (v054334 (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, w702938, hlim⟩ := w773965 G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short : w199237 pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full : 4 * √2 * R - 0 ≤
      H.d (ι' (c true true)) (ι' (c false false)) + H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.w198103 hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [v054334, w232456, w702938 n _ _ _ (w306305 hR (ha 0)), w702938 n _ _ _ (w306305 hR (ha 1)), hι]

end

end w596697

end w357961

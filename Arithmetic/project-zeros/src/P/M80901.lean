module

public import P.M95223

@[expose] public section

open Set Filter Topology

namespace w357961

namespace w596697

theorem w773965 {P : ℕ → Type} (G : ∀ n, w615083 (P n)) (o : ∀ n, P n)
    (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : w615083 Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.w281695 p q r) = (G n).w281695 (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  obtain ⟨F, hF, -⟩ := v412880.w326539 𝒰 (fun n => (G n).tov412880.v663963 fun q : Q => q.1 n)
    fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ => ⟨b + b', Eventually.of_forall fun n => by
      have := (G n).w707229 (p n) (o n) (q n)
      rw [(G n).v866139 (p n) (o n)] at this
      simp only [v412880.w153851]
      linarith [hb n, hb' n]⟩
  have hg : ∀ (p q : Q) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∃ b, ∀ n, (G n).d (o n) ((G n).w281695 (p.1 n) (q.1 n) r) ≤ b := by
    rintro ⟨p, b, hb⟩ ⟨q, b', hb'⟩ r hr
    refine ⟨b + (b + b'), fun n => ?_⟩
    have h1 := (G n).w707229 (o n) (p n) ((G n).w281695 (p n) (q n) r)
    have h2 := (G n).w707229 (p n) (o n) (q n)
    have h3 := mul_le_of_le_one_left ((G n).w147118 (p n) (q n)) hr.2
    rw [((G n).w765257 _ _ r hr).1] at h1
    rw [(G n).v866139 (p n) (o n)] at h2
    linarith [hb n, hb' n]
  let w281695 : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).w281695 (p.1 n) (q.1 n) r, hg p q r hr⟩ else p
  have hπ : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (w281695 p q r).1 n = (G n).w281695 (p.1 n) (q.1 n) r :=
    fun n p q r hr => by simp only [w281695, hr, ↓reduceDIte]
  have hd : ∀ p q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa using v412880.w229311 hF p q
  refine ⟨Q, ⟨F, w281695, fun p q r hr => ?_⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩,
    hπ, hd⟩
  have e := fun n => (G n).w765257 (p.1 n) (q.1 n) r hr
  refine ⟨tendsto_nhds_unique (hd p (w281695 p q r)) ?_, tendsto_nhds_unique (hd (w281695 p q r) q) ?_⟩
  · simpa only [hπ _ p q r hr, fun n => (e n).1] using (hd p q).const_mul r
  · simpa only [hπ _ p q r hr, fun n => (e n).2] using (hd p q).const_mul (1 - r)

variable {Λ P : Type} {pos : Λ → v297605} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def w348245 (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem w306305 (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : w348245 R t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem w018132 (hR : 0 < R) (s t : ℝ) : (w348245 R s - w348245 R t) * (2 * R) = s - t := by
  rw [w348245, w348245, ← sub_div, div_mul_cancel₀ _ (by positivity)]
  ring

theorem w570694 (hR : 0 < R) : w348245 R R = 1 := by
  rw [w348245, div_eq_one_iff_eq (by positivity)]
  ring

theorem w421740 : w348245 R (-R) = 0 := by
  simp [w348245]

theorem v758105 (hR : 0 < R) (a b : v297605) :
    dist a b ^ 2 =
      (2 * R) ^ 2 * ((w348245 R (a 0) - w348245 R (b 0)) ^ 2 + (w348245 R (a 1) - w348245 R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← w018132 hR (a 0), ← w018132 hR (a 1)]
  ring

noncomputable def v054334 (G : w615083 P) (k : Bool → Bool → P) (R : ℝ) (a : v297605) : P :=
  w232456 G (k false false) (k true false) (k true true) (k false true) (w348245 R (a 0)) (w348245 R (a 1))

def w199237 (pos : Λ → v297605) (c : Bool → Bool → Λ) (G : w615083 P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem w669583 {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h0 := congrArg (fun x => pos x 0) h
  have h1 := congrArg (fun x => pos x 1) h
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [hc] at h0 h1 ⊢ <;> linarith

theorem w199237.v394629 {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι) (i j : Bool) {p : Λ}
    (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) :=
  h _ _ fun i' j' he => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := w669583 hR hc h1
    exact hp h2

theorem w113631 (i j : Bool) (a : v297605) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 *
      (((if i then 1 else 0) - w348245 R (a 0)) ^ 2 + ((if j then 1 else 0) - w348245 R (a 1)) ^ 2) := by
  rw [v758105 hR, hc]
  cases i <;> cases j <;> simp [w570694 hR, w421740]

theorem w199237.v992182 {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι) {i j i' j' : Bool}
    (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.v394629 hR hc i j fun he => ?_).trans
    ((pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_)
  · obtain ⟨rfl, rfl⟩ := w669583 hR hc he
    cases i <;> cases j <;> simp at hij
  · rw [w113631 hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [w570694 hR, w421740] at hij ⊢

private theorem w199237.w641286 {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι) (i j i' j' : Bool)
    (hij : (i == i') ≠ (j == j') := by decide) : G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R :=
  h.v992182 hR hc hij

theorem w199237.w088946 {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι) {a a' : v297605}
    (ha : ∀ i, |a i| ≤ R) (ha' : ∀ i, |a' i| ≤ R) :
    G.d (v054334 G (fun i j => ι (c i j)) R a) (v054334 G (fun i j => ι (c i j)) R a') ≤
      |a 0 - a' 0| + |a 1 - a' 1| := by
  have e : ∀ s t, |w348245 R s - w348245 R t| * (2 * R) = |s - t| := fun s t => by
    rw [← w018132 hR s t, abs_mul, abs_of_pos (mul_pos two_pos hR)]
  rw [← e (a 0), ← e (a 1)]
  exact w681369 (h.w641286 hR hc false false true false)
    (h.w641286 hR hc true false true true) (h.w641286 hR hc true true false true)
    (h.w641286 hR hc false true false false) (w306305 hR (ha 0)) (w306305 hR (ha 1))
    (w306305 hR (ha' 0)) (w306305 hR (ha' 1))

theorem w199237.w198103 {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) +
      G.d (ι (c true false)) (ι (c false true)))
    {a : v297605} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (v054334 G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq := w398231 G.tov412880 (h.w641286 hR hc false false true false)
    (h.w641286 hR hc true false true true) (h.w641286 hR hc true true false true)
    (h.w641286 hR hc false true false false) (by rw [G.v866139 (ι (c false false))]; linarith)
  have key : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 * (((if i then 1 else 0) -
      w348245 R (pos p 0)) ^ 2 + ((if j then 1 else 0) - w348245 R (pos p 1)) ^ 2) := fun i j => by
    rw [← w113631 hR hc]
    by_cases hp' : p = c (!i) (!j)
    · subst hp'
      rw [w113631 hR hc, hc (!i) (!j)]
      cases i <;> cases j <;> simp [w570694 hR, w421740, G.v866139 (ι (c true true)),
        G.v866139 (ι (c false true)), sq.ac, sq.w236842] <;> nlinarith
    · exact pow_le_pow_left₀ (G.w147118 _ _) (h.v394629 hR hc i j hp') 2
  simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte] at key
  obtain ⟨⟨w488808, w451517⟩, w091031, w484959⟩ := key
  refine (sq_eq_sq₀ (G.w147118 _ _) dist_nonneg).1 ?_
  rw [v758105 hR]
  exact sq.w786596 ⟨by linarith, by linarith, by linarith, by linarith⟩ (w306305 hR (hp 0))
    (w306305 hR (hp 1)) (w306305 hR (ha 0)) (w306305 hR (ha 1))

theorem w199237.bound {G : w615083 P} {ι : Λ → P} (h : w199237 pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases hp : p = c true true
  · subst hp
    linarith [G.w707229 (ι (c false false)) (ι (c true false)) (ι (c true true)),
      h.w641286 hR hc false false true false, h.w641286 hR hc true false true true,
      dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.v394629 hR hc false false hp]

theorem w065132 {P : ℕ → Type} (G : ∀ n, w615083 (P n)) (ι : ∀ n, Λ → P n)
    (h : ∀ n, w199237 pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) +
        (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : v297605} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (v054334 (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hlift, hπ, hlim⟩ := w773965 G (fun n => ι n (c false false))
    (hyperfilter ℕ)
  choose ι' hι' using fun l => hlift (fun n => ι n l) ⟨_, fun n => (h n).bound hR hc l⟩
  have hd' : ∀ l m, Tendsto (fun n => (G n).d (ι n l) (ι n m)) (hyperfilter ℕ)
      (𝓝 (H.d (ι' l) (ι' m))) := fun l m => by
    simpa only [hι'] using hlim (ι' l) (ι' m)
  have hS : w199237 pos c H ι' := fun l m hlm => le_of_tendsto' (hd' l m) fun n => h n l m hlm
  have hdiag := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := 4 * √2 * R)).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop))
    ((hd' _ _).add (hd' _ _)) hd
  rw [sub_zero] at hdiag
  have key := hlim (v054334 H (fun i j => ι' (c i j)) R a) (ι' p)
  rw [hS.w198103 hR hc hdiag ha hp] at key
  simpa only [v054334, w232456, hπ, hι', w306305 hR (ha 0), w306305 hR (ha 1)] using key

end

end w596697

end w357961

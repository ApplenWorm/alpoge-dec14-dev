import P.M53904

open MvPolynomial w357961.w560388.w846893

namespace w439130.w286904

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem w819523 {σ : Type} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem w654840 (b : v174850 (w158898 2 (m + 1))) :
    Finsupp.weight (fun v : v973332 (w158898 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ w573381
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) w573381]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem w793972 {u ω : v973332 (w158898 2 (m + 1)) → ℤ}
    {z : w300491 p (Fin 2) (v129527 K (w158898 2 (m + 1)))}
    (hz : ∀ v : v973332 (w158898 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (w548559.w178168 K u).F (ω v))
    (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine w548559.w731466.1 (w548559.w560912.v912193 _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]; exact w548559.w789809 u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem w874708 :
    (w317477 p (w158898 2 (m + 1)) K 0).coeff 0 = (X ⟨(0, 0), Nat.succ_pos m⟩ : v129527 K (w158898 2 (m + 1))) := by
  simp [w317477]

private theorem w442169 {u : v973332 (w158898 2 (m + 1)) → ℤ} {c : ℕ → ℤ} (h₀ : 0 ≤ c 0)
    (h : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ c j) (j : ℕ) :
    (w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff).coeff j ∈ (w548559.w178168 K u).F (c j) := by
  simp only [w548559.w261492, w317477, WittVector.coeff_mk]
  split_ifs with h₁ h₂
  · subst h₁; exact w548559.w957124 u h₀ (w548559.w178168 K u).one
  · exact w548559.w957124 u (h j h₂ (Nat.pos_of_ne_zero h₁)) (w548559.w901833 u _)
  · exact zero_mem _

private theorem w901761 {u : v973332 (w158898 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (h : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (w317477 p (w158898 2 (m + 1)) K 1).coeff j ∈ (w548559.w178168 K u).F (c j) := by
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h₁
  · exact w548559.w957124 u (h j h₁) (w548559.w901833 u _)
  · exact zero_mem _

private theorem w591038 [Fact p.Prime] (e : ℕ) {u ω : v973332 (w158898 2 (m + 1)) → ℤ}
    (h₀ : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : v129527 K (w158898 2 (m + 1))) *
        w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (w548559.w178168 K u).F (ω ⟨(0, j), hj⟩))
    (h₁ : ∀ j (hj : j < m + 1),
      (w317477 p (w158898 2 (m + 1)) K 1).coeff j ∈ (w548559.w178168 K u).F (ω ⟨(1, j), hj⟩))
    (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [w667821, w874708]
  refine w793972 (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h₀ j hj
  · exact h₁ j hj

private theorem w360291 [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * w731930 p a 0 := by
  intro b hb
  let u : v973332 (w158898 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hW : w548559.w265716 (w548559.w178168 K u) 0 m (w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      w442169 (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj w095346 => by simp [u, w095346.ne']) j
  have hz := (w548559.w265716.w742607 (m := m) (p := p)
    (w548559.w901833 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := w591038 (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        w901761 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [w819523, w819523, w654840] at this

private theorem w798813 [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m e (monomial a 1)).support, s * w731930 p b 1 ≤ s * w731930 p a 1 := by
  intro b hb
  let u : v973332 (w158898 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : w548559.w265716 (w548559.w178168 K u) 0 m (w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      w442169 (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (w548559.w265716.w742607 (m := m) (p := p)
    (w548559.w901833 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := w591038 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using w901761 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [w819523, w819523] at this

private theorem w665614 [Fact p.Prime] [CharP K p] (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m 1 (monomial a 1)).support, w731930 p b 0 ≤ 2 * w731930 p a 0 := by
  intro b hb
  let u : v973332 (w158898 2 (m + 1)) → ℤ := fun v => 1 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : w548559.w265716 (w548559.w178168 K u) 1 m (w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      w442169 (m := m) (c := fun j => 1 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (w548559.w265716.w742607 (m := m) (p := p)
    (w548559.w901833 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow 1)
  have := w591038 (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by
      convert hz j (Nat.lt_succ_iff.mp hj) using 2
      simp [u])
    (fun j hj => by
      simpa [u] using
        w901761 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [w819523, w819523, one_mul] at this
  unfold w731930
  exact_mod_cast this

private theorem w018969 [Fact p.Prime] [CharP K p] (e : ℕ) (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m e (monomial a 1)).support, w287677 p m b ≤ w287677 p m a := by
  intro b hb
  let u : v973332 (w158898 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := w548559.w957124 (R := K) u
  have hW : w548559.w790130 (w548559.w178168 K u) 0 m (w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      w442169 (m := m) (c := fun j => (0 + j) * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hT : w548559.w790130 (w548559.w178168 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : v129527 K (w158898 2 (m + 1)))) :=
    w548559.w265716.toR hm
      (w548559.w265716.w742607 (by simpa [u] using w548559.w901833 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hz := w548559.w790130.mul hm hT (w548559.w790130.pow hm hW e)
  have := w591038 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => w901761 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [w548559.w891024, w548559.w891024] at this
  exact_mod_cast this

theorem w285464 : w362693 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, w018969 e a b hb⟩, fun b hb => ?_⟩
  · have h₁ := w360291 1 e a b hb
    have h₂ := w360291 (-1) e a b hb
    omega
  · have h₁ := w798813 1 e a b hb
    have h₂ := w798813 (-1) e a b hb
    omega
  · have h₁ := w360291 1 1 a b hb
    have h₂ := w360291 (-1) 1 a b hb
    have h₃ := w665614 a b hb
    omega

end w439130.w286904

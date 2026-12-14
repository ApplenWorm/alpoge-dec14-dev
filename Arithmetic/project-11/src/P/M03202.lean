import P.M09440
import P.M14500

open MvPolynomial w357961.w560388.w846893

namespace w439130.w286904

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem w677199 (b : v174850 (w158898 2 (m + 1))) :
    Finsupp.weight (fun v : v973332 (w158898 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ w573381
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) w573381]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem w901761 {u : v973332 (w158898 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (hle : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (w317477 p (w158898 2 (m + 1)) K 1).coeff j ∈ (w548559.w178168 K u).F (c j) := by
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with hj
  · exact w548559.w957124 u (hle j hj) (w548559.w901833 u _)
  · exact zero_mem _

private theorem w920563 [Fact p.Prime] (e : ℕ) {u : v973332 (w158898 2 (m + 1)) → ℤ} {δ : ℤ}
    (hδ : 0 ≤ δ)
    (hle : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ * (p : ℤ) ^ j) :
    w548559.w265716 (w548559.w178168 K u) (u ⟨(0, 0), Nat.succ_pos m⟩ + e * δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : v129527 K (w158898 2 (m + 1))) *
        w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff ^ e) :=
  have w313712 : w548559.w265716 (w548559.w178168 K u) δ m (w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff) :=
    fun j _ => w706232 0 (c := fun j => δ * (p : ℤ) ^ j) (by simpa using hδ) hle j
  (w548559.w265716.w742607 (w548559.w901833 u _)).mul (w313712.pow e)

private theorem w591038 [Fact p.Prime] (e : ℕ) {u ω : v973332 (w158898 2 (m + 1)) → ℤ}
    (w623877 : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : v129527 K (w158898 2 (m + 1))) *
        w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (w548559.w178168 K u).F (ω ⟨(0, j), hj⟩))
    (w522194 : ∀ j (hj : j < m + 1),
      (w317477 p (w158898 2 (m + 1)) K 1).coeff j ∈ (w548559.w178168 K u).F (ω ⟨(1, j), hj⟩))
    (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [w667821, w711854.w181528 (dep := w158898 2 (m + 1)) (l := 0) (Nat.succ_pos m)]
  refine w275981 (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact w623877 j hj
  · exact w522194 j hj

private theorem w360291 [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * w731930 p a 0 := by
  intro b hb
  let u : v973332 (w158898 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have w623877 := w920563 (p := p) (K := K) e (u := u) le_rfl fun j _ w095346 => by
    simp [u, w095346.ne']
  have w696798 := w591038 (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using w623877 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        w901761 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [w199531, w199531, w677199] at w696798

private theorem w039960 [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m e (monomial a 1)).support, s * w731930 p b 1 ≤ s * w731930 p a 1 := by
  intro b hb
  let u : v973332 (w158898 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have w623877 := w920563 (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have w696798 := w591038 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using w623877 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using w901761 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [w199531, w199531] at w696798

private theorem w439656 [Fact p.Prime] (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m 1 (monomial a 1)).support, w731930 p b 0 ≤ 2 * w731930 p a 0 := by
  intro b hb
  let u : v973332 (w158898 2 (m + 1)) → ℤ := fun v => ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have w623877 := w920563 (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have w696798 := w591038 (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by simpa [u] using w623877 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        w901761 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [w199531, w548559.w891024] at w696798
  unfold w731930
  exact_mod_cast w696798

private theorem w536302 [Fact p.Prime] [CharP K p] (e : ℕ) (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w667821 p K m e (monomial a 1)).support, w287677 p m b ≤ w287677 p m a := by
  intro b hb
  let u : v973332 (w158898 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := w548559.w957124 (R := K) u
  have w313712 : w548559.w790130 (w548559.w178168 K u) 0 m (w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff) :=
    fun j _ => by
      simpa using w706232 (dep := w158898 2 (m + 1)) 0 (c := fun j => j * (p : ℤ) ^ j)
        (by simp) (fun j hj _ => by simp [u]) j
  have w239111 : w548559.w790130 (w548559.w178168 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : v129527 K (w158898 2 (m + 1)))) :=
    w548559.w265716.toR hm
      (w548559.w265716.w742607 (by simpa [u] using w548559.w901833 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have w623877 := w548559.w790130.mul hm w239111 (w548559.w790130.pow hm w313712 e)
  have w696798 := w591038 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using w623877 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => w901761 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [w548559.w891024, w548559.w891024] at w696798
  exact_mod_cast w696798

theorem w285464 : w362693 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, w536302 e a b hb⟩, fun b hb => ?_⟩
  · have hle := w360291 1 e a b hb
    have w112245 := w360291 (-1) e a b hb
    omega
  · have hle := w039960 1 e a b hb
    have w112245 := w039960 (-1) e a b hb
    omega
  ·
    have w112245 := w360291 (-1) 1 a b hb
    have w895881 := w439656 a b hb
    omega

end w439130.w286904

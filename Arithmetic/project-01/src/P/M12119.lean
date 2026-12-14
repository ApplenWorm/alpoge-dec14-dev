import P.M66174
import P.M64260

namespace w595962.v240081.w064460

open w242173.K w123946 w807688 w544855

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem w942215 {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (w811617 (Fin g))} {q : ℕ}
    {F : V (Fin g) → ℂ} (h : w463289 Ω Λ q F) (c : ℂ) : w463289 Ω Λ q (c • F) :=
  ⟨h.1.smul c, fun l hl => funext fun x => by
    have := congrFun (h.2 l hl) x
    simp only [v159054, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [mul_left_comm, this]⟩

theorem w768766 (red : w138543) {X : w544855 g k Γ} {N : ℕ} (N₀ : N ≠ 0)
    (four : 4 ∣ N) (form : ∀ b, w463289 X.Ω X.lattice (N ^ 2) (w871485 N X.Ω b)) {p : ℕ}
    [Fact p.Prime] (p₂ : p ≠ 2) {e : w340002 →+* ℂ} {ι : w340002 →+* PadicAlgCl p} {σ : Γ} {γ : RingAut w340002}
    (hσ : ∀ z, σ.1 (e z) = e (γ z)) (hγ : w963085 ι 1 γ) {y : w529675 (Fin g) 8 → w340002}
    (hy : v760179 e y (w071700 8 X.Ω)) (w499190 : w546031 ι y) (w990904 : X.w746031 σ (w871485 N X.Ω)) :
    X.w644599 σ p := by
  obtain ⟨c, hc⟩ := four
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => N₀ (by rw [hc, h, mul_zero])
  have h4 : c * 4 = N := by rw [hc, mul_comm]
  obtain ⟨d, -, hd⟩ := w990904
  intro n P hn hP
  refine w581231 (fun m m₀ P => v361597 _ m₀ P) (X.action σ) Fact.out (l := k * c)
    (mul_ne_zero X.ne_zero c₀.ne') (fun m Q hm hQ => ?_) n P hn hP
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective Q
  have m₀ : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have ht : m • t ∈ X.lattice := (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hQ)
  obtain ⟨t', mv⟩ := X.w292467 σ (n := 2 * m) (by positivity) t
  have act : X.action σ (t : w811617 (Fin g) ⧸ X.lattice) = t' := by
    have h₁ := w492574.v873494 (by positivity) (one_dvd _) mv
    rwa [w492574, Nat.cast_one, inv_one, one_smul, one_smul] at h₁
  have ht' : m • t' ∈ X.lattice := mv.v891801 (by positivity) ht
  have val (b) : σ.1 (w871485 N X.Ω b (v382633 t)) = d * w871485 N X.Ω b (v382633 t') := by
    simpa using w134051 (w942215 (form b) d) (hd b) m₀ ht mv
  have rel : σ.1 ∘ (w871485 4 X.Ω · (v382633 (c • t))) = d • (w871485 4 X.Ω · (v382633 (c • t'))) := by
    funext b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, w882731, w893227 c₀ h4]
    exact val _
  have mem : c • t - c • t' ∈ w829584 (Fin g) := red g p X.Ω e ι y σ.1 γ (c • t) (c • t') m d X.w499241 p₂ hy w499190
    hσ hγ hm (by rw [← smul_sub, smul_comm, smul_sub m t t']; exact nsmul_mem (X.le (sub_mem ht ht')) c) rel
  have z := (QuotientAddGroup.eq_zero_iff _).2 (X.exponent _ mem)
  rw [act, ← neg_eq_zero, ← z]
  simp only [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, mul_smul, neg_sub]

end w595962.v240081.w064460

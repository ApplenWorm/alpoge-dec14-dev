import P.M38097
import P.M65476

namespace w595962

private theorem w412042 {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ} (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (w232854 ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
        neg_zero]

private theorem w803955 {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q, 3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ) (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine w412042 (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine w412042 U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem w112990 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (w803955 (div 3 three_ne_zero) k₀ S h j P o)

section Model

open w814108 w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428

theorem w080764.w484671 {g p : ℕ} [Fact p.Prime] {ι : w340002 →+* PadicAlgCl p} {e : w340002 →+* ℂ} {c c' : ℂ}
    {y y' : w529675 (Fin g) 9 → w340002} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) (r : w080764 ι y) :
    w080764 ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := w906315 ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : w870640} [NumberField K] [NumberField M] {A : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ w207321 A} [Fact p.Prime] {ι : w340002 →+* PadicAlgCl p}

omit [NumberField K] in
theorem w099779 (b : w269095 A X π) (t : p ≠ 3)
    (all : (∀ γ : v419327 K, w963085 ι 1 γ.1 → ∀ (j : ℕ) (P : w207321 A), 3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : v419327 K, w963085 ι 1 γ.1 → ∀ (N : ℕ) (P : w207321 A), ¬ p ∣ N → N • P = 0 → γ • P = P) :
    (∀ γ : v419327 K, w963085 ι 1 γ.1 → ∀ (N : ℕ) (P : w207321 A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : v419327 K, w963085 ι 1 γ.1 → ∀ P : w207321 A, 3 • P = 0 → γ • P = P) ∧ ∃ a₀, v527728 ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (w853522 t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ => all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w232854 ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.w670872 τ (w217432.v163401 b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (w217432.v163401 b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.w691979.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := w793211 γ.1 (S ∪ Finset.univ.image fun i => (β i : w340002))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : w963085 ι 1 (γ ^ k).1 := by simpa only [one_pow] using w152963 f k
  refine w112990 (fun n z => (w123946.v490912 K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine w581231 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.w069986 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.w069986 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.w670872 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.w073952 t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

open w807688 w242173.K

variable {K : w870640} [NumberField K] {A : w589644 K} {e : w340002 →+* ℂ} {g k : ℕ}

theorem w683817.w486358 (F : w683817 A e g) {Ω} {y : w529675 (Fin g) 9 → w340002} (k₀ : k ≠ 0)
    (cover : w041200 F.exp.ker Ω k) (rep : v760179 e y (w071700 9 Ω)) (w129731 : w702416 A) {w : w793557 K}
    (t : ¬ w385141 w 3) : w966096 A w ↔ ∀ E : v200799 w, w080764 E.e y ∧ ∀ s : v419327 K, w963085 E.e 1 s.1 →
      ∀ P : w207321 A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, w568087, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := w129731 e g F
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨P, hP⟩ := s.w867373
  let j : V (Fin g) →+ w357067.w664428.w632472 (w357067.w664428.w321856 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (w443008 Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    w357067.w664428.w954979 (A := w357067.w664428.w321856 A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact w239205.T.w118873.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (w357067.w664428.w996971 _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := w239205.T.w118873.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (w357067.w664428.w996971 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, N₀, hj⟩ hε
  have point (c : w529675 (Fin g) 9) : w123946.v382633 (w123946.w837989 c) = v749107 c := by ext <;> simp [v749107, w123946.v382633, w123946.w837989]
  have value (c) : κ * e (y c) = X.c * e (X.θ (w123946.w837989 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.w457948.w456816 (w123946.w837989 c) :)
  have c₀ : X.c ≠ 0 := (w892023.w335630 X.w457948 0).elim fun _ => left_ne_zero_of_mul
  have w269440 (E : v200799 w) (m : ℕ) : w385141 w m ↔ E.p ∣ m :=
    (v790910.v200799.w093269 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : v200799 w) : E.p ≠ 3 := fun q => t ((w269440 E 3).2 q.dvd)
  have key (E : v200799 w) := w099779 (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.w890162 (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (w402964 (ne E)).2
    ((h E).1.w484671 w568087 value)⟩ γ f m R fun d => o ((w269440 E m).2 d)⟩
  obtain ⟨three, w599872⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((w269440 E m).1 d)
  exact ⟨((w402964 (ne E)).1 w599872).w484671 c₀ fun a => (value a).symm, three⟩

end w595962

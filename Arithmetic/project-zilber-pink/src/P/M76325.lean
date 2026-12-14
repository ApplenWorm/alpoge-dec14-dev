import P.M97268
import P.M00159
import P.M20682
import P.M62718
import P.M10256

set_option autoImplicit false
noncomputable section
namespace w399838.B
attribute [local irreducible] w299695.E w299695.w731930
open Matrix w581521
open w810138 (w300491 w006465 w217070)
open w299695 (w524132 E Le w350593 v791119 w938564 up w718892 w633640)
open w299695.U (A)

theorem w931419.mono {n : ℕ} {L : w148367 n} {J Γ} {C C' : ℕ → ℕ} (h : w931419 L J Γ C) (l : ∀ δ, C δ ≤ C' δ) : w931419 L J Γ C' :=
  fun V v => ⟨(h V v).1, fun δ c => let ⟨a, b, d⟩ := (h V v).2 δ c
    ⟨a, b.trans (l δ), fun W w => let ⟨Z, ⟨T, t1, t2⟩, z⟩ := d W w
      ⟨Z, ⟨T, fun f m => (t1 f m).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t2⟩, z⟩⟩⟩
theorem w623087.mono {D : w063846} {R R' : ℕ} (h : w623087 D R) (l : R ≤ R') : w623087 D R' :=
  ⟨h.1.mono l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩,
    h.2.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 l)⟩⟩
theorem w224898 {n g m R R' : ℕ} {L : w148367 n} {J} {c : w174642.v748001 L J g m} (h : w781627 c R) (l : R ≤ R') : w781627 c R' :=
  ⟨h.1.trans l, h.2.1.trans l, fun i a b => w942054 (h.2.2.1 i a b) l, fun i a b => w942054 (h.2.2.2 i a b) l⟩
theorem v498322 {n R R' : ℕ} {L : w148367 n} {J Γ} (h : v185394 L J Γ R) (l : R ≤ R') : v185394 L J Γ R' :=
  ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem w357546 {κ : Type} {a b : ℕ} {P : MvPolynomial κ ℂ} (h : w299695.w042895 Set.univ a P) (l : a ≤ b) : w299695.w042895 Set.univ b P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem w712124 {m x k a : ℕ} (w279451 : w524132 x) (h : A m x k a) (j : ℕ) : A m x (k + 2 * j) (E j a) := by
  induction j with
  | zero => rwa [w299695.w360356]
  | succ j ih => rw [add_comm j, ← w299695.w579519, mul_add, add_comm (2 * 1), ← add_assoc]; exact ih.w926895 w279451
theorem w606573 (M y : ℕ) (b : w524132 y) (l : M ≤ y) (n : ℕ) : A 3 y (3 * n) ((fun δ => ack 8 (δ + M + 3))^[n] y) := by
  induction n with
  | zero => exact A.v570375 le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (A.v602622 b (Le.add (Le.add (Le.v570375 ih) (Le.v570375 (A.v570375 l))) Le.v952775)).v350253
theorem fin (x : ℕ) : ack 10 (x + 65536 + 400) ≤ ack 12 (x + 1) := by
  have a : x + 12 ≤ ack 12 x := (add_comm x 12).trans_le (add_lt_ack 12 x).le
  refine le_trans ?_ ((ack_le_ack (le_refl 11) a).trans_eq (ack_succ_succ 11 x).symm)
  refine w299695.U.w118797 10 (y := x + 11) (le_trans ?_ (w299695.U.w118797 10 (y := x + 10) (add_lt_ack _ _).le))
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 10 by norm_num) le_rfl)
  have := Nat.lt_two_pow_self (n := x)
  rw [ack_three, show 10 + 1 + (x + 10) + 3 = x + 24 by ring, pow_add]
  omega
theorem v952775 {s g R M N q b Δ R' δ : ℕ} (g1 : g ≤ E 8 (s + 65536)) (r : R = E 8 (s + 65536) + E 20 (w299695.w499190 g)) (m : M ≤ E 21 R) (n : N ≤ M)
    (w087246 : q ≤ R) (w747348 : b ≤ E 1 M) (d : Δ ≤ E 60 R) (r' : R' ≤ E 60 R) :
    E 1 (2 * q * b * ((fun δ => ack 8 (δ + M + 3))^[g ^ 2 + 2] (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) ^ (g ^ 2 + 2) + 4 ^ g) + R') ≤
      ack 12 (δ + s + 1) := by
  refine le_trans ?_ (fin (δ + s))
  have w279451 : w524132 (δ + s + 65536) := Nat.le_add_left _ _
  have a0 : A 4 (δ + s + 65536) 16 (E 8 (s + 65536)) := w712124 w279451 (A.v570375 (k := 0) (by omega)) 8
  have w412269 : A 4 (δ + s + 65536) 16 g := g1.trans a0
  have a1 : A 4 (δ + s + 65536) 21 (w299695.w499190 g) := A.v602622 w279451 (Le.v576702 (Le.v570375 (A.v602622 w279451 (Le.add (Le.v570375 w412269) Le.v952775)).v350253))
  have a2 : A 4 (δ + s + 65536) 63 R := r.trans_le (A.v602622 w279451 (Le.add (Le.v570375 a0.mono) (Le.v570375 (w712124 w279451 a1 20))))
  have a3 : A 4 (δ + s + 65536) 183 (E 60 R) := w712124 w279451 a2 60
  have am : A 4 (δ + s + 65536) 183 M := (up m).trans a3
  have w085426 : A 4 (δ + s + 65536) 185 b := w747348.trans (am.w926895 w279451)
  have w560602 : A 4 (δ + s + 65536) 186 (ack 8 (Δ + M + 3)) := (A.v602622 w279451 (Le.add (Le.add (Le.v570375 (d.trans a3)) (Le.v570375 am)) Le.v952775)).v350253
  have w531508 : A 4 (δ + s + 65536) 187 (E 1 (δ + R')) := (A.v602622 w279451 (Le.add (Le.v570375 (A.v570375 (by omega))) (Le.v570375 (r'.trans a3)))).w926895 w279451
  have l : M + 65536 ≤ ack 8 (Δ + M + 3) := by
    refine le_trans ?_ (w299695.U.w118797 7 (y := Δ + M + 2) (w299695.U.w118797 7 (y := Δ + M + 1) (add_lt_ack _ _).le))
    refine le_trans ?_ (ack_le_ack (show 3 ≤ 7 by norm_num) (add_lt_ack _ _).le)
    have := Nat.lt_two_pow_self (n := Δ + M)
    rw [ack_three, show 7 + (7 + 1 + (Δ + M + 1)) + 3 = Δ + M + 19 by ring, pow_add _ _ 19]
    omega
  have w142267 : A 4 (δ + s + 65536) 189 (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) := A.v602622 w279451 (Le.add (Le.mul (Le.v570375
    (d.trans a3.mono)) (Le.mul (Le.mul Le.v952775 (Le.v570375 w085426.mono)) (Le.v570375 w531508))) (Le.v570375 w560602.mono))
  have i := w606573 M (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) (le_trans (by omega) (l.trans (Nat.le_add_left _ _)))
    (le_trans (by omega) (l.trans (Nat.le_add_left _ _))) (g ^ 2 + 2)
  have gg : ∀ k j, Le (j + 3) (ack (4 + 6) (δ + s + 65536 + (16 + k))) (g ^ 2 + 2) := fun k j =>
    Le.add (Le.pow (Le.v570375 (w412269.mono (Nat.le_add_right _ _))) Le.v952775) Le.v952775
  have a7 := i.trans (A.v602622 w279451 (Le.add (Le.v570375 w142267) (Le.mul Le.v952775 (gg 173 _)))).v350253
  exact ((A.v602622 w279451 (Le.add (Le.mul (Le.mul (Le.mul Le.v952775 (Le.v570375 (w087246.trans a2.mono))) (Le.v570375 w085426.mono)) (Le.add (Le.pow (Le.v570375 a7)
    (gg 176 _)) (Le.pow Le.v952775 (Le.v570375 w412269.mono)))) (Le.v570375 (r'.trans a3.mono)))).w926895 w279451).mono

theorem top (pt : w174642.w188430) (on : w174642.w242089) : w424917 := fun w481204 bal w026007 den sep w001567 w671916 mul w877883 w317965 fib w627843 w312980 w730706 w632206 w899098 good w120055
    n L J₀ Γ s g₀ m₀ c₀ h₀ h₁ h₂ h₃ h₄ => by
  let D : w063846 := ⟨n, L, J₀, h₀⟩
  have n0 : w623087 D (s + 65536) := ⟨Nat.le_add_left _ _, ⟨h₁.1.trans (Nat.le_add_right _ _), fun i j k => (h₁.2 i j k).trans
    (Nat.cast_le.2 (Nat.le_add_right _ _))⟩, h₄.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩⟩
  obtain ⟨g, m, c, q, q0, w087246, cs, w283160⟩ := bal D g₀ m₀ c₀ _ n0 (w224898 h₃ (Nat.le_add_right _ _))
  obtain ⟨y, u, tr, -⟩ := w481204 D _ n0
  choose! τ w384715 using on g _ m _ _ c D.mem
  obtain ⟨R, hR⟩ : ∃ R, R = E 8 (s + 65536) + E 20 (w299695.w499190 g) := ⟨_, rfl⟩
  have r1 : E 8 (s + 65536) ≤ R := (Nat.le_add_right _ _).trans_eq hR.symm
  have r2 : E 20 (w299695.w499190 g) ≤ R := (Nat.le_add_left _ _).trans_eq hR.symm
  have n1 := n0.mono ((w633640 8 _).trans r1)
  have b := n1.1
  have c1 := w224898 cs r1
  have w586492 := good g _ (Nat.factorial_pos _) dvd_rfl
  have w460362 : (0 : ℝ) < 1 / w810138.N.v040221 g := one_div_pos.2 (by exact_mod_cast w810138.N.w546157 g)
  have w039537 : (1 / w810138.N.v040221 g : ℝ)⁻¹ ≤ R := by rw [one_div, inv_inv]; exact_mod_cast w586492.red.2.2.trans r2
  have w293067 : ∀ k, w434890 g (E k R) := fun k => ⟨_, w460362, w299695.w003310 k w039537, fun σ h => (w586492.red.1 σ h).imp fun _ => w586492.red.2.1 _⟩
  obtain ⟨B, w747348, w321856⟩ := w026007 D g m c R n1 c1 q τ q0 w283160 w384715
  obtain ⟨N₀, d1, d2⟩ := den D g m c R n1 c1
  obtain ⟨N, w314287, w966260, sp⟩ := sep D g m c R n1 c1 (w299695.w360356 R ▸ w293067 0) τ w384715
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N * w299695.w499190 g := ⟨_, rfl⟩
  have M0 : 0 < M := (Nat.mul_pos (Nat.mul_pos three_pos w314287) (Nat.factorial_pos _)).trans_eq hM.symm
  have w064955 : M ≤ E 21 R := hM.trans_le (v791119 b (.mul (.mul .v952775 (.v570375 w966260)) (.v570375 (w718892 _ ((w633640 20 _).trans r2)))))
  have M2 : ∀ k, E k M ≤ E (k + 21) R := fun k => (w299695.w689939 k w064955).trans_eq (w299695.w579519 _ _ _)
  have w457948 : w299695.w499190 g ∣ M := by rw [hM]; exact dvd_mul_left _ _
  obtain ⟨bM, w285131⟩ := w299695.U.w914996 M0 w457948
  obtain ⟨lv, w525304, w665339⟩ := w312980 g M M0 w457948
  obtain ⟨w841755, cg⟩ := mul g M _ lv.1
  obtain ⟨𝒥, w456816⟩ := w671916 D g _ τ B q y u w321856 tr
  have fx : ∀ v : w295602 D.n ℝ, W.w093127 1 *ᵥ v = v := fun v => by rw [show W.w093127 1 = 1 from w581521.L.w261683, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (w473129 D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ w006465 g M, w594461 τ γ δ :=
    ⟨(w926680.R.w682678 w321856 1 ⊓ (w006465 g M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have lm : w156585 τ M Λ := ⟨hΛ, fun δ d x hx x' hx' e => by
    have w269440 : (N : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact ((dvd_mul_left N 3).mul_right _).mul_left 2)
    obtain k | k := (good g M M0 w457948).base.w602365 δ d
    · exact sp δ (fun i j => w269440.trans (k i j)) x hx x' hx' e
    have w571971 := fun x hx => v805736.Top.w573010 w810138.w465531 δ (w384715 x hx).1.1
    obtain ⟨γ, t⟩ := sp ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => w269440.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (w571971 x hx).symm)
    exact ⟨γ, t.1, fun x hx => (t.2 x hx).trans (w571971 x hx)⟩⟩
  have w674330 := w001567 D g _ τ B q (2 * M ^ 2) (E 22 R) Λ (n1.mono (w633640 _ _)) w321856 (w293067 22) (w718892 _ c1.1) (up w747348) (w718892 _ (w087246.trans r1))
    (by positivity) (v791119 b (.mul .v952775 (.pow (.v570375 w064955) .v952775))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => w926680.R.v905798 k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩
  have ad := w174642.B.v620471 w810138.w890549 (w384715 _ w964983.P.w350410)
  obtain ⟨⟨Z, w617143, w020316⟩, up'⟩ := w627843 g M _ _ _ lv ad (fib g M _ _ (E 44 R) N₀ _ _ (good g M M0 w457948) w525304 (up (M2 20)) (M2 23)
    ((w120055 g _ R b c1.1 w460362 w039537).mono (w299695.w956890 le_rfl)) ad d2 (up d1))
  rw [w299695.w579519] at w674330 w617143 up'
  have w277002 : 0 < 8 * M ^ 2 * (Fintype.card (w810138.w529675 g M)).factorial := by positivity
  have w583709 : 8 * M ^ 2 * (Fintype.card (w810138.w529675 g M)).factorial ≤ E 1 M := w938564 bM (.mul (.mul .v952775 (.pow (.v570375 le_rfl) .v952775))
    (.v576702 (.v558824 (by simp) (.pow (.v570375 le_rfl) (.add (.v570375 w285131) (.v570375 w285131))))))
  have ev : Even (8 * M ^ 2 * (Fintype.card (w810138.w529675 g M)).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (w810138.w529675 g M)).factorial = β at w841755 w277002 w583709 ev
  have cm : Monotone fun δ => ack 8 (δ + M + 3) := fun _ _ h => ack_le_ack le_rfl (by omega)
  have am : Monotone fun k => E (2 + 44) R * (2 * β * k) + ack 8 (E (2 + 44) R + M + 3) := fun _ _ h => by beta_reduce; gcongr
  have w823203 : 3 ∣ M := by rw [hM]; exact (dvd_mul_right 3 N).mul_right _
  refine w931419.mono (w899098 D Λ Γ _ _ (b.E _) w674330 (v498322 h₂ (w718892 _ ((Nat.le_add_right _ _).trans ((w633640 8 _).trans r1)))) ?_
    (w632206 D g m c τ M Λ _ (fun ω => 2 * q * β * (ω + 4 ^ g)) _ w384715 lv lm am
      (fun x => (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (w877883 D g m c τ M _ Λ _ β 𝒥 w384715 lv.1 w823203 lm (by omega) w277002 ev w841755 w456816) (fun k f h => ?_) fun δ V v o =>
        w730706 g M _ _ _ V lv cm (fun x => le_trans (by omega) (lt_ack_right 8 _).le) w665339 w020316.1 (((w665339 _ Z w617143).2.2 _ w020316).imp fun _ k =>
          ⟨fun P p => w357546 (k.1 P p) (Nat.le_add_left _ _), k.2⟩) v o))
    fun δ => v952775 cs.1 hR w064955 le_rfl (w087246.trans r1) w583709 (up le_rfl) (up le_rfl)
  · exact fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (cm.iterate _ (am h)) _) _)
  obtain ⟨w, w247127, w187560⟩ := w317965 D g m c τ M _ Λ _ β 𝒥 w384715 lv.1 w823203 lm (by omega) w277002 ev w841755 w456816 k f h
  have e : τ '' w283547 D f = {σ ∈ w810138.v232593 c.v674267 | w σ = 0} := Set.ext fun σ => ⟨by
    rintro ⟨x, hx, rfl⟩
    exact ⟨(w384715 x hx.1).1, (w187560 x hx.1).2 hx⟩, fun ⟨h1, h2⟩ => by
      obtain ⟨x, hx, o⟩ := pt g _ m _ _ c D.mem σ h1
      obtain rfl : τ x = σ := (w810138.w550940 g).2.1 (w384715 x hx).1.1 h1.1 ((w384715 x hx).2.trans o.2.symm)
      exact ⟨x, (w187560 x hx).1 h2, rfl⟩⟩
  rw [e]
  exact ⟨(up' _ w w247127).1, fun Y w223984 y2 w501625 => ((up' _ w w247127).2 Y w223984 y2 w501625).imp fun _ k => ⟨w357546 k.1 (Nat.le_add_right _ _), k.2⟩⟩

end w399838.B

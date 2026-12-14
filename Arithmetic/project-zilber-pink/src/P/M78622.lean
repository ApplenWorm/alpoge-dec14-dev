import P.M64320
import P.M67857
import P.M01167
import P.M15253
import P.M04983
import P.M87340
import P.M77392
import P.M53158
import P.M12715

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.w891328.w374256
section
open w581521 MvPolynomial w909238 U.v129527
variable {n r M R R' : ℕ} {L : w148367 n} {J J' : Fin n → ℝ} {θ : Fin r → w196953 L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem w876625 : w620157 L J θ Λ R ζ ↔ w333690 L (v202846 L J) (w293545 L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (w727371 L).1 (c i), fun j f hf => e j f ((w727371 L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (w727371 L).2 (e i), fun j f hf => g j f ((w727371 L).1 hf)⟩, p, q, s, t⟩⟩
theorem w603052 : w620157 L J θ (w499190 L J M) R ζ ↔ v827334 L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem w072477 (h : w620157 L J θ Λ R ζ) (l : R ≤ R') : w620157 L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, w117227 R P → w117227 R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem w420935 (m : J ∈ v202846 L J') (h : w620157 L J θ Λ R ζ) : ∃ θ', w620157 L J' θ' Λ R ζ ∧ v439092 L J' θ' = v439092 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', w333690 L (v202846 L J') (w293545 L J') (fun _ => Λ) θ' 0 R ζ ∧
      w500268 L (v202846 L J') (w293545 L J') θ' = w500268 L (v202846 L J) (w293545 L J) θ := by
    rw [← w126603 L m, ← w082110 L m]
    exact ⟨θ, w876625.1 h, rfl⟩
  exact ⟨θ', w876625.2 p, q⟩
theorem w969163 (m : J ∈ v202846 L J') (h : Pair L J Λ M R) : Pair L J' Λ M R := by
  obtain ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h
  obtain ⟨w223361, w747348, w583709⟩ := w420935 m b
  obtain ⟨θ', c1, c2⟩ := w420935 m (w603052.2 c)
  rw [w085445 (w126603 L m)] at c1
  exact ⟨r, r', w223361, θ', g, ζ, Z, a, w747348, w603052.1 c1, fun y u => by rw [w583709, c2]; exact d y ((w126603 L m).ge u)⟩
theorem v498322 {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩

end
open w581521 w399838.K w399838.U.w313887 w909238 U.v129527 MvPolynomial

theorem w230821 (R : ℕ) : R < A 1 R := lt_ack_right 6 R
theorem w053395 (R : ℕ) : R ≤ A 1 R := (lt_ack_right 6 R).le
attribute [local irreducible] A
theorem w865037 {n M R R' : ℕ} {L : w148367 n} {J Λ} (h : Pair L J Λ M R) (l : R ≤ R') : Pair L J Λ M R' :=
  let ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h; ⟨r, r', Θ, θ, g, ζ, Z, a, w072477 b l, w603052.1 (w072477 (w603052.2 c) l), d⟩
section
variable {D : w063846} {M k r j N m c : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (w473129 D.n)}
theorem triv (z : w524132 c) : w775528 D M (k * j) (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) (D.w499190 M) 0 ∧
    v071449 c (X (.inr none) : MvPolynomial (Fin r ⊕ Option (Fin 0)) ℂ) ∧ w878349 (X (.inr none)) D (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) θ j :=
  ⟨⟨⟨fun _ a => a.elim0, fun _ _ => ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩⟩, fun _ _ => Function.injective_of_subsingleton _, le_rfl,
    fun _ h => iff_of_true h fun _ _ => Subsingleton.elim _ _, fun _ => ⟨1, one_mem _, fun _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨(totalDegree_X _).trans_le (le_trans (by decide) z), fun μ => w037932 z (by rw [coeff_X']; split_ifs <;> simp)⟩,
    fun _ _ _ _ _ _ => by simp [w891328.ev], 0, fun _ _ => (norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le (zero_mul _).ge⟩
theorem w851177 (z : w524132 c) (l : r + j + m ≤ c) (l' : k ≤ c) :
    ∃ n, k * (j + 1) + n ≤ A 1 c ∧ Nonempty (Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) := by
  have : w219439 (w407511 z) r 0 := ⟨show r ≤ c by omega⟩
  have : w219439 (w407511 z) j 0 := ⟨show j ≤ c by omega⟩
  have : w219439 (w407511 z) m 0 := ⟨show m ≤ c by omega⟩
  have : w219439 (w407511 z) k 0 := ⟨l'⟩
  exact ⟨Fintype.card ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)), w294069 z _, ⟨(Fintype.equivFin _).symm⟩⟩
variable (M0 : 0 < M) (w654583 : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : v568754.w654877 D M θ k)
include M0 w654583 B wt
theorem v224196 (w510753 : w780759) (re : w672629) (w457948 : w730581) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.w499190 M ≤ D.w499190 1) (w271445 : 0 < j) (z : w524132 c)
    (l : r + j + m ≤ c) (l' : k ≤ c) (w738747 : w671894 c (· ∈ w915899 D.X θ)) {u : _ → Fin N → Fin m → ℂ} {q Φ} (p : v071449 c Φ)
    (c1 : w775528 D M (k * j) u Γ q) (w628036 : w878349 Φ D u θ j) : Pair D.L D.y₀ Γ M (A 20 (A 1 c)) := by
  obtain ⟨c2, p2, w538570⟩ := triv (D := D) (M := M) (k := k) (j := j) (θ := θ) z
  have w910061 : 65536 ≤ A 1 c := Nat.le_trans z (w053395 c)
  obtain ⟨ζ, w457948⟩ := w457948 (A 1 c) w910061
  have w579066 : 0 < k * (j + 1) := Nat.mul_pos wt.1 j.succ_pos
  obtain ⟨n₁, l₁, ⟨e₁⟩⟩ := w851177 (𝒯 := 𝒯) z l l'
  obtain ⟨n₂, l₂, ⟨e₂⟩⟩ := w851177 (𝒯 := 𝒯) (j := j) (m := 0) z (by omega) l'
  obtain ⟨Θ, w915672, w905775⟩ := @w457948 D Γ (c1.2.2.1.trans le) (k * (j + 1)) _ (_) (fun y => w011396 𝒯 j (θ y) (u y q)) n₁ e₁ w579066 l₁
    (w510753 D M k r θ 𝒯 M0 w654583 B wt one j N m u Γ q Φ c w271445 z l w738747 p c1 w628036)
    (re D M k r θ 𝒯 M0 w654583 B wt one j N m u Γ q w271445 c1)
  obtain ⟨θ', w383179, w550517⟩ := @w457948 D (D.w499190 M) le (k * (j + 1)) _ (_) (fun y => w011396 𝒯 j (θ y) Fin.elim0) n₂ e₂ w579066 l₂
    (w510753 D M k r θ 𝒯 M0 w654583 B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 _ c w271445 z (by omega) w738747 p2 c2 w538570)
    (re D M k r θ 𝒯 M0 w654583 B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 w271445 c2)
  refine ⟨n₂, n₁, Θ, θ', e₁.symm ∘ Prod.map id (Sum.map id Fin.elim0) ∘ e₂, ζ, _, e₁.symm.injective.comp ((Function.injective_id.prodMap
    (Function.injective_id.sumMap (Function.injective_of_subsingleton _))).comp e₂.injective), w915672, w603052.1 w383179,
    fun y u => ⟨w905775 y u, (w550517 y u).trans (congrArg _ (funext fun x => funext fun i => ?_))⟩⟩
  simp only [Function.comp, Equiv.apply_symm_apply]
  obtain ⟨p, a | a⟩ := e₂ i
  exacts [rfl, a.elim0]
theorem w511153 (w636601 : w435188) (sh : w500266) {F : ℕ → ℕ} {R R' : ℕ} (Q : w561525.w161096 F D R) (h : R ≤ R') (v : w926680.w816164 D Γ R') (le : Γ ≤ D.w499190 M)
    (i0 : Γ.relIndex (D.w499190 M) ≠ 0) (z : w524132 c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.v426578 D, ∃ (u : _ → Fin (Γ.relIndex (D.w499190 M)) → Fin m → ℂ), ∃ o, w775528 D M (k * j) u Γ o :=
  sh D M (k * j) _ Γ le w654583 i0 (fun n f => Q.dim R' h Γ _ n f v)
    (w636601 D M k r θ 𝒯 M0 w654583 B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (w636601 : w435188) (sh : w500266) (w942729 : w915041) (w510753 : w780759) (re : w672629) (w457948 : w730581) {F : ℕ → ℕ} (g : w265480 F) {R : ℕ} (b : w524132 R)
    (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.w499190 M ≤ D.w499190 a) (Q : w561525.w161096 F D ((w601798 g b).v836415 1)) (w899098 : v185394 D.L D.y₀ Γ R)
    (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (w601798 g b).v836415 2) (w570428 : k ≤ (w601798 g b).v836415 2) (w738747 : w671894 ((w601798 g b).v836415 9) (· ∈ w915899 D.X θ)) :
    Pair D.L D.y₀ (Γ ⊓ D.w499190 M) M ((w601798 g b).v836415 99) := by
  obtain ⟨T, t1, t2⟩ := w899098.2
  obtain ⟨i0, w674330⟩ := v498322 (Λ := D.w499190 M) fun γ u => t2 γ (((w581521.L.w229411 D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 w674330
  have v := w926680.J.w441847 (D := D) w581521.L.w229411 M0
  rw [inf_eq_left.2 (le 3 w654583)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.w499190 M) (D.w499190 M) (D.w499190 3) inf_le_right (le 3 w654583)
  obtain ⟨j, w626790⟩ : ∃ j, j = A 1 ((w601798 g b).v836415 2) := ⟨_, rfl⟩
  have w271445 : 0 < j := (Nat.zero_le _).trans_lt ((w230821 _).trans_eq w626790.symm)
  have : w219439 (w601798 g b) M 0 := ⟨l⟩
  have : w219439 (w601798 g b) D.n 0 := ⟨l'⟩
  have : w219439 (w601798 g b) r 2 := ⟨n1⟩
  have : w219439 (w601798 g b) k 2 := ⟨w570428⟩
  have : w219439 (w601798 g b) j 3 := ⟨w626790.le.trans (w411932 g b 2 1 le_rfl)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (w601798 g b).v836415 3 := o097893 _ _ _
  obtain ⟨m, m1, u, q, w321856⟩ := w511153 M0 w654583 B wt w636601 sh Q (R' := (w601798 g b).v836415 3) (w601798 g b).up ⟨inf_le_right.trans (le 3 w654583),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (w674330.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((w601798 g b).w774495 2) (o097893 _ _ _) n1 w570428 w626790.ge
  generalize (Γ ⊓ D.w499190 M).relIndex (D.w499190 M) = N at u q w321856 w674330
  have : w219439 (w601798 g b) N 0 := ⟨w674330.trans t1⟩
  have a2 : (w601798 g b).v836415 4 * (k * j + 1) ^ D.n ≤ (w601798 g b).v836415 9 := o097893 _ _ _
  have : w219439 (w601798 g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((w601798 g b).v639272 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (w601798 g b).v836415 12 := o097893 _ _ _
  have w560602 : r + j + m ≤ (w601798 g b).v836415 15 := o097893 _ _ _
  have w531508 : F ((w601798 g b).v836415 1) ≤ (w601798 g b).v836415 12 := ((w601798 g b).v639272 1).ge.trans (w601798 g b).up
  obtain ⟨Φ, u', q', p1, c1, w628036⟩ := w942729 D M k r θ 𝒯 M0 w654583 B wt j N m u _ q _ ((w601798 g b).w774495 12) a3
    (w561525.w893988 (Q.gen _ le_rfl M ⟨M0, w654583, o097893 _ _ _⟩) w531508) (P.w377051 w738747 (w601798 g b).up) w321856
  have e : A 20 ((w601798 g b).v836415 12) ≤ (w601798 g b).v836415 15 := (w411932 g b 12 3 le_rfl).trans (w601798 g b).up
  have e' : A 1 ((w601798 g b).v836415 15) ≤ (w601798 g b).v836415 16 := (w411932 g b 15 1 le_rfl).trans (w601798 g b).up
  exact w865037 (v224196 M0 w654583 B wt w510753 re w457948 one (le 1 (one_dvd M)) w271445 ((w601798 g b).w774495 15) w560602 (o097893 _ _ _) (P.w377051 w738747 (w601798 g b).up)
    ⟨p1.1.trans e, fun μ => w802943 (p1.2 μ) e⟩ c1 w628036) ((w411932 g b 16 3 e').trans (w601798 g b).up)
end
theorem v908891 : w991711 := fun w636601 sh w942729 w510753 re w457948 F ok al n L J M s m sl M0 w654583 l Γ w899098 => by
  have g := ok.w779923.1.tow265480
  have b : w524132 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (w601798 g b).v836415 i := fun i => le_self_add.trans ((w601798 g b).up (Nat.zero_le i))
  have w710186 : ∀ i, v721114 L ((w601798 g b).v836415 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', w630743, w367541⟩ := ok.w253539 n L _ b (w710186 0) J m
  rw [← w085445 (w126603 L w630743)]
  refine w969163 w630743 ?_
  replace w899098 : v185394 L J' Γ s := by
    unfold v185394 at w899098 ⊢
    rwa [w975816 (w126603 L w630743)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : w063846, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ w630743⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : w224615 D ((w601798 g b).v836415 1) := ⟨(w601798 g b).w774495 1, w710186 1, w367541⟩
  have lv : v080436 M ((w601798 g b).v836415 1) := ⟨M0, w654583, l.trans (o 1)⟩
  obtain ⟨S, N, w597550⟩ := w801752 ok.w457948
  have e2 := (w601798 g b).v639272 1
  have u0 : w042989 ((w601798 g b).v836415 1) ≤ (w601798 g b).v836415 2 := (ok.w779923.1.w085608 _).trans e2.ge
  obtain ⟨n1, ⟨k, w570428, -, w450000, w357546, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : w219439 (w601798 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.w710101 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.w779923 D D α 0 M M _ sd sd lv lv a1 (fun _ => w037932 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have w738747 : w671894 ((w601798 g b).v836415 9) (· ∈ w915899 D.X ((S.C D).θ M)) := P.w377051 ((((w673381.v376620 (s := w601798 g b) (P.w377051 gp u0)).comp _
    (fun x => (x, x)) _).v694194 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((w601798 g b).up (by decide))
  have B := ((S.C D).base M M0 w654583).1
  have w109143 := fun γ => ((w581521.L.w229411 D M).1 γ).1
  have le : ∀ a, a ∣ M → D.w499190 M ≤ D.w499190 a := fun a d γ u =>
    ((w581521.L.w229411 D a).1 γ).2 ⟨(w109143 γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((w109143 γ u).2 i j)⟩
  have wt : v568754.w654877 D M ((S.C D).θ M) k := ⟨w450000, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨w964983.P.w887782 (w813371.w029398 w357546 p).1 e, fun γ u y v => by
    rw [e y v, e _ ((w109143 γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (w813371.w029398 w357546 p).2 γ u y v⟩⟩⟩
  exact w865037 (mid M0 w654583 B wt w636601 sh w942729 w510753 re w457948 g b one le (al D _ sd).1 ⟨w899098.1, w899098.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩ (l.trans (o 0))
    (w710186 0).1 (n1.trans u0) (w570428.trans u0) w738747) (G.w963564 g ok.w779923.2 s b)

end w399838.w891328.w374256

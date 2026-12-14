import P.M30058
import P.M39048
import P.M42269
import P.M41102
import P.M52432

section

open w403962.w738372 w403962.w732699
namespace w595962

open Height Module

variable {g k N c c' : ℕ} {L κ : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype κ]
    {δ ω : κ → L} {i : L →+* ℂ}
  {X : w544855 g k ⊤} (D : X.w616018 N i) {a a' : w340506 (Fin g)}
    {p y : v892385 (Fin g) N → L}

private theorem w574805 {α : Type} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {Λ : AddSubgroup (w882018 (Fin g))} {q : ℕ}
    {F : α → w340506 (Fin g) → ℂ} (h : ∀ s, w463289 Ω Λ q (F s)) (t : Finset α) :
    w463289 Ω Λ (t.card * q) fun a => ∏ s ∈ t, F s a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => 1, differentiable_const _, fun a => by
      simp [w244397]⟩, fun l _ => funext fun a => by simp [w360844, w244397]⟩
  | insert s t hs ih =>
    simp only [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, add_mul, one_mul,
      add_comm (_ * q)]
    exact (h s).mul ih

open Classical in
private noncomputable def v973109 {β : Type} (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) (s : L ≃ₐ[ℚ] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois ℚ L] in
open Classical in
private theorem w766683 {β : Type} (F : (L ≃ₐ[ℚ] L) → β → ℂ) (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) :
    ∏ s, F s (v973109 J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, v973109, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [v973109, dite_eq_right s.2])

namespace w544855.w616018

theorem w844408 (u : L ≃ₐ[ℚ] L) (J : (L ≃ₐ[ℚ] L) → v892385 (Fin g) N) :
    w463289 X.Ω X.lattice (finrank ℚ L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact w574805 (fun s => D.w211539 (u * s) (J s)) _

omit [Fintype κ] in
theorem w806976 (δ : κ → L) (v) :
    w463289 X.Ω X.lattice (finrank ℚ L * N ^ 2) (D.trace δ v) := by
  have := (w168773 X.Ω X.lattice (finrank ℚ L * N ^ 2)).sum_mem (t := Finset.univ) fun u _ =>
    (w168773 _ _ _).smul_mem (i (u (δ v.1))) (D.w844408 u v.2)
  convert this using 1
  refine Iff.of_eq (congrArg _ (funext fun a => ?_))
  simp [trace]

omit [Fintype κ] in
theorem w730684 (δ : κ → L) (hp : ∀ s : L ≃ₐ[ℚ] L, v760179 i (s ∘ p) fun b =>
    D.form s b a) :
    v760179 (algebraMap ℚ ℂ) (w250290 δ p) (D.trace δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  have h : algebraMap ℚ ℂ (w250290 δ p v) = i (algebraMap ℚ L (w250290 δ p v)) := by simp
  rw [Pi.smul_apply, Function.comp_apply, h, w250290, trace_eq_sum_automorphisms, map_sum,
    smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def w593418 (a : w340506 (Fin g)) (u : L ≃ₐ[ℚ] L) :
    Matrix ((L ≃ₐ[ℚ] L) → v892385 (Fin g) N) (Option (Fin g)) ℂ :=
  w789767 (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem w560349 (δ : κ → L) (a : w340506 (Fin g)) : w789767 (D.trace δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * D.w593418 a u v.2 j := by
  ext v j
  exact w290643 (φ := fun u (v : κ × ((L ≃ₐ[ℚ] L) → v892385 (Fin g) N)) x => ∏ s,
    D.form (u * s) (v.2 s) x)
    (fun u v => (D.w844408 u v.2).1) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois ℚ L] in
open Classical in
private theorem w832723 (N₀ : N ≠ 0) (a : w340506 (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
    w368697 (D.w593418 a 1) (fun t => v973109 J (I t)) =
      (∏ s, D.form s.1 (J s) a) ^ (g + 1) * (e * v466447 N X.Ω ((N : ℝ) • a) I) := by
  obtain ⟨e, e₀, he⟩ := w796392 X.w499241 N₀ a
  refine ⟨e, e₀, fun J I => ?_⟩
  have h := congrFun (w223958 (fun b => (D.w211539 1 b).1)
    (w574805 (fun s => D.w211539 s.1 (J s)) Finset.univ).1 a) I
  rw [show D.form 1 = fun b x => v779970 N X.Ω ((N : ℝ) • x) b from funext₂ D.w800783, he] at h
  refine Eq.trans (congrArg Matrix.det ?_) h
  ext t j
  simp only [w593418, w789767, Matrix.submatrix_apply, Matrix.of_apply, one_mul, ← D.w800783,
    fun x => w766683 fun s b => D.form s b x]

theorem w331688 (h : w577365 c δ ω) (N₀ : N ≠ 0) (hN : Even N) (ne : ∀ s, ∃ b,
    D.form s b a ≠ 0) :
    w368697 (w789767 (D.trace δ) a) ≠ 0 := by
  classical
  choose J w513829 using ne
  obtain ⟨e, e₀, he⟩ := D.w832723 N₀ a
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (w117025 N₀ hN X.Ω X.w499241 ((N : ℝ) • a))
  rw [w560349]
  refine h.w382258 i (Function.ne_iff.2 ⟨fun t => v973109 (fun s => J s.1) (I t), ?_⟩)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => w513829 s)) (mul_ne_zero e₀ hI)

omit [IsGalois ℚ L] in
private theorem w419849 (h : w577365 c δ ω) (J a) :
    ∑ j, i (ω j) * D.trace δ (j, J) a = ∏ s, D.form s (J s) a := by
  classical
  have key (u : L ≃ₐ[ℚ] L) : ∑ j, i (ω j) * i (u (δ j)) = if u = 1 then 1 else 0 := by
    refine (h.sum_eq i (i.comp u)).trans (if_congr ⟨fun e => AlgEquiv.ext fun x => ?_, fun e =>
      ?_⟩ rfl rfl)
    · exact i.injective (DFunLike.congr_fun e x).symm
    · rw [e]
      rfl
  simp only [trace, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, key]

omit [IsGalois ℚ L] in
theorem w378275 (h : w577365 c δ ω) (ne : ∀ s, ∃ b, D.form s b a ≠ 0) {z : ℂ}
    (e : (D.trace δ · a) = z • (D.trace δ · a')) :
    ∃ z' : ℂ, v779970 N X.Ω ((N : ℝ) • a) = z' • v779970 N X.Ω ((N : ℝ) • a') := by
  classical
  choose J w513829 using ne
  have E₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => w513829 s
  refine ⟨z * (∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1},
    D.form s.1 (J s) a') / ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a,
    funext fun b => ?_⟩
  have h₁ := D.w419849 h (v973109 (fun s => J s.1) b) a
  simp only [fun v => congrFun e v, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    D.w419849 h, w766683 fun s b => D.form s b a, w766683 fun s b => D.form s b a',
      D.w800783] at h₁
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff E₀, ← h₁]
  ring

theorem w908750 (h : w577365 c δ ω) (N₀ : N ≠ 0) (hN : Even N) (w464261 : w545929 g N c')
    (hy : v760179 i y (w071700 N X.Ω)) (hp : ∀ s : L ≃ₐ[ℚ] L, v760179 i (s ∘ p) fun b =>
      D.form s b a) {π}
    (hπ : v760179 (algebraMap ℚ ℂ) π (w368697 (w789767 (D.trace δ) a))) :
    logHeight y / finrank ℚ L - (c' + (g + 1) * ((Fintype.card κ + finrank ℚ L) * c) : ℕ) +
      (g + 1) * logHeight (w250290 δ p) ≤ logHeight π := by
  classical
  rw [w560349] at hπ
  obtain ⟨Y, ⟨u, u₀, hu⟩, hY⟩ := h.w384406 i (D.w593418 a) hπ
  obtain ⟨e, e₀, he⟩ := D.w832723 N₀ a
  have hx : v760179 i p (v779970 N X.Ω ((N : ℝ) • a)) := by simpa only [D.w800783] using! hp 1
  choose f f₀ hf using hp
  have t₀ := w117025 N₀ hN X.Ω X.w499241 ((N : ℝ) • a)
  have p₀ : p ≠ 0 := by
    rintro rfl
    obtain ⟨r, -, hr⟩ := hx
    refine t₀ (funext fun I => Matrix.det_eq_zero_of_column_eq_zero none fun t => ?_)
    simpa [v779970] using congrFun hr (I t)
  obtain ⟨b, hb⟩ := Function.ne_iff.1 p₀
  let E (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → v892385 (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => v973109 J (I t)) =
      ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) *
        (e * v466447 N X.Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → v892385 (Fin g) N) : L :=
    (Y fun t => v973109 (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
  have h₂ (I) : v466447 N X.Ω ((N : ℝ) • a) I =
      u / ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) ^ (g + 1) * e) * i (w I) := by
    have := (map_ne_zero i).2 E₀
    rw [map_div₀, map_pow, div_mul_div_comm, h₁, mul_pow]
    field_simp
  have w₀ : w ≠ 0 := fun z => t₀ (funext fun I => by simp [h₂, z])
  have h₃ (J I) : (Y fun t => v973109 J (I t)) = (E ^ (g + 1)) J * w I := by
    refine i.injective (mul_left_cancel₀ u₀ ?_)
    rw [h₁, h₂, map_mul, Pi.pow_apply, map_pow, mul_pow]
    field_simp
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h₄ : logHeight E + logHeight p = finrank ℚ L * logHeight p := by
    have k (s : L ≃ₐ[ℚ] L) : logHeight (fun b => s (p b)) = logHeight p :=
      (div_left_inj' d₀.ne').1 (w569378 (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[ℚ] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → v892385 (Fin g) N) × (_ →
    v892385 (Fin g) N)) t => v973109 q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀,
    logHeight_pow] at h₅
  have h₆ := w464261 L i X.Ω _ y p w X.w499241 hy hx ⟨_,
    div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.w047000 p) (show (0 : ℝ) ≤ finrank ℚ L *
    (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  push_cast at h₅ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end w544855.w616018

end w595962

end

section

open w403962.v050459 w403962.w732699
namespace w595962

open Height Module

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem w544855.w948751.v900834 (w290733 : w313156.w299671 e C) (w464261 : w545929 g N c)
    (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : w544855 g k ⊤} (sep : X.w948751 r) (r₀ : r ≠ 0) (hd : d = w933826 g k N)
    (hn : n = w311484 g k N d) (hr : (w931695 e N d n).factorial ∣ r) :
      X.v144756.encard ≤ ((2 * 3 ^ w660672 g d n c
      (∑ m ∈ Finset.range (w987445 e n (w695650 n * d + 1)),
        C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.w014242 N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := w356216 L
  have hF : w119604 (finrank ℚ L) ≤ w119604 d := by
    unfold w119604
    gcongr
  choose a ha using fun m : X.v144756 => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : v760179 i (p b hb) (v779970 N X.Ω ((N : ℝ) • w940000 b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.w800783 · (w940000 b))).symm.trans h.2⟩
  have ne (b : w882018 (Fin g)) (hb : (b : w882018 (Fin g) ⧸ X.lattice) ∈ X.v144756) (s) :
    ∃ l, D.form s l (w940000 b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', w568087, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (w971493 X.w499241 even N₀ ((N : ℝ) • w940000 b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero w568087 fun z => hl (by
      simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : w882018 (Fin g)) : w882018 (Fin g) ⧸ X.lattice) ∈ X.v144756 :=
    fun σ => map_zero _
  have hy : v760179 i (p 0 zero) (w071700 N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [w944069 X.w499241, show w940000 (0 : w882018 (Fin g)) = 0 by
      ext <;> simp [w940000]]
    simp [w360844, w071700, w040172, w922061]
  choose J w513829 using ne 0 zero
  have hE := D.w844408 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 :=
    fun z => Finset.prod_ne_zero_iff.2 (fun s _ => w513829 s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.w806976 δ
  have mem (m : X.v144756) : (a m : w882018 (Fin g) ⧸ X.lattice) ∈ X.v144756 := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) →
    v892385 (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, w002451,
      Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, w311484, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) :
    logHeight (w250290 δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * w119604 d : ℕ) := by
    have h₁ := frame.w047000 (p b hb)
    have h₂ := w117552 X.w499241 N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := w123647 b
      obtain ⟨l, hl⟩ := w145018.1 hm
      exact_mod_cast w627107 (a := w940000 b) ⟨m, l, m₀, .trans (by
        ext <;> simp [w940000]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg)
      (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := w493333 w290733 (n := n) (r := w695650 n * d + 1) (p := fun (x : {x | ∀ s, ∃ b,
    D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => w789767 (D.trace δ) x) (w544855.w031822 theta hE E₀ hS)
    (fun j Q hQ z x => w993661 (fun l => (theta l).1) hQ
      (w544855.w040853 theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.w331688 frame N₀ even x.2)
    (fun f => (w544855.w095477 theta (by positivity) f).imp fun _ q =>
      ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, w311484]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold w100696
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : w882018 (Fin g) // (b : w882018 (Fin g) ⧸ X.lattice) ∈ X.v144756} =>
      ⟨w940000 b, ne b b.2⟩)
    (fun b => D.w730684 δ (hp b b.2))
    (fun j hj Q hQ z x => sep.w712243 r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * w119604 d) : ℕ)) (by
      positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.w908750 frame N₀ even w464261 hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (w632496 (X.w029741 (mul_ne_zero X.ne_zero N₀))
    (x := fun m => w250290 δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz =>
      ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.w730684 δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.w331688 frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [w660672, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.w730684 δ (hp _ (mem m))
    obtain ⟨κ', w568087, hκ'⟩ := D.w730684 δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.w378275 frame (ne _ (mem m)) (z := κ * z / κ') (a' :=
      w940000 (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := w323216 X.w499241 N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (w145018.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [w940000, mul_sub]

theorem v983619 (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k =>
    f (g, k)).sum).sum,
    fun hf => w470174.w233243 (w470174.w223731 (by
      fun_prop) (w470174.w233243 (w470174.w223731 (by
        fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (w312143 (fun k => f (g, k)) (by omega)).trans (w312143
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

end w595962

end

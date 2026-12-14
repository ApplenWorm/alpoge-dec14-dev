import P.M73067
import P.M98873
import P.M34072
import P.M10160

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w209888.w543396
open Matrix w581521.L w581521.w234091 w581521.w234091.w475849 w581521.w234091.w006108 w581521.w234091.w566471
open w810138 (w163463)
open w810138.w645496.T (w798397 v655071)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : w063846} {U V : w508236 D.n} {x x' y : w295602 D.n ℝ} {t : w295602 D.n ℤ} {γ : w473129 D.n} {w915899 : D.v410370} {σ : ℂ ≃+* ℂ} {u v : ℕ → w427199 D.n ℤ}

theorem w898133 (h : x ∈ D.v460018 V y) : D.v460018 V x = D.v460018 V y := by
  exact Set.ext fun z => and_congr_right' ⟨fun a => sub_add_sub_cancel z x y ▸ add_mem a h.2,
    fun a => sub_sub_sub_cancel_right z x y ▸ sub_mem a h.2⟩
theorem w543918 (h : w323984 D.L D.y₀ γ) : (D.w481399 U).map (w430843 γ).mulVecLin = D.w481399 (U.map (w430843 γ).mulVecLin) := by
  have i : ∀ a, w656176 ℚ γ *ᵥ a = 0 ↔ a = 0 := fun a => ⟨fun e => by
    rw [← one_mulVec a, ← (w619373 γ).2, ← mulVec_mulVec, e, mulVec_zero], fun e => by rw [e, mulVec_zero]⟩
  have k : ∀ z, w656176 ℚ γ *ᵥ z ∈ D.w481399 (U.map (w430843 γ).mulVecLin) ↔ z ∈ D.w481399 U := fun z => by
    rw [w860166, w860166]
    exact Set.forall_mem_image.trans (forall₂_congr fun a _ => (congrArg (· = 0) (w954675.w059037 (w787498 h) a z)).to_iff.symm.trans (i _))
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z m => (k z).2 m) fun z m => ?_
  have e : w656176 ℚ γ *ᵥ w656176 ℚ γ⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, (w619373 γ).1, one_mulVec]
  exact ⟨_, (k _).1 (e.symm ▸ m), e⟩
theorem w153599 (h : V ≤ D.w481399 U) : U ≤ D.w481399 V := by
  exact fun a m => w860166.2 fun b k => by rw [w605519, w860166.1 (h k) a m, neg_zero]
theorem w118672 (h : x ∈ D.v460018 (D.w481399 U) y) : ∀ w ∈ w398963 U, ad D.L ℝ x *ᵥ w = ad D.L ℝ y *ᵥ w := by
  intro w m
  rw [← sub_eq_zero, ← sub_mulVec, ← w550753, w605519, w796401.1 h.2 w m, neg_zero]
theorem w983705 (w109547 : D.v970510 U y) (h : x ∈ D.v460018 (D.w481399 U) y) : D.v970510 U x := by
  exact ⟨⟨h.1, w109547.1.2.1, fun a m => w118672 h _ (w663332 m) ▸ w109547.1.2.2 a m⟩, fun W s l => w109547.2 W s fun w m => l ⟨m.1,
    -(ad D.L ℝ y *ᵥ w), by rw [mulVecLin_apply, mulVec_neg, w118672 h _ (w922871 w109547.1.2.2 w m.1), w769347 w109547.1.1 m.2, neg_neg]⟩⟩
theorem w956568 (g : w323984 D.L D.y₀ γ) : v027078 D (γ.1 *ᵥ t) (γ.1 *ᵥ t) = v027078 D t t := by
  conv_rhs => rw [v027078, ← w924887 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem w679376 (w222901 : w112019) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (w883369 : w792789) (w942729 : w481345) (bs : w175482)
    (P P' : w473129 D.n) {c : ℝ} (hc : 0 < c) : ∃ k : ℕ, ∀ y U (B : ℕ), D.v035323 P c y → D.v970510 U y → D.v699124 U B →
    ∃ S : Finset (w295602 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.v460018 (D.w481399 U) y, ∀ γ ∈ D.w499190 3, w234091.w290982 D (D.w481399 U) t x →
      |v027078 D t t| ≤ B → D.v035323 P' c (v089970 γ x) → v089970 γ x ∈ S := by
  obtain ⟨a, ha⟩ := w942729 D
  obtain ⟨C1, h1⟩ := w120055 w222901 P hc
  obtain ⟨w171972, h2⟩ := w120055 w222901 P' hc
  obtain ⟨w534748, h3⟩ := bs D P P' c hc
  obtain ⟨w790561, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := v024928 ((2 * (C w171972 * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈w790561⌉₊ * (.X + 1) + C ⌈w534748⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U B r w109547 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, w138154, -⟩ := w924829 D U y w109547.1
  obtain ⟨s, v, w165243, -⟩ := h1 U y B r w109547.1 d
  obtain ⟨N, nb, w833574⟩ := (ha (D.w481399 U) _ ((ha U _ s).2 ⊥ (show (⊥ : w508236 D.n) ≤ _ from bot_le)).2).1 y w138154
  obtain ⟨S, S1, w649985⟩ := v655071 (w171972 * N ^ 2 + ⌈w790561⌉₊ * (B + 1) + ⌈w534748⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : w295602 D.n ℝ) => ∃ V t, D.w496948 V p ∧ D.v547096 V N (of fun i j => d (0, i, j)) ∧
      w234091.w290982 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - w163463 (of fun i j => d (2, i, j)) *ᵥ y ∈ w398963 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, w560602, w531508⟩ ⟨V', t', w747348, w583709, w462446, w810668, w623347⟩
    obtain rfl := le_antisymm (w487574 a2 a1 fun _ => (w583709.2 _).1) (w487574 w583709 w747348 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (w304938 D.mem
      (by rw [w773200, w773200, w560602, w810668] : ad D.L ℚ (w684624 t) = ad D.L ℚ (w684624 t'))) i)
    refine w224287 w497427 w747348 ⟨a1.1, ((w398963 V).smul_mem_iff (v918797 w165243).ne').1 ?_⟩ a3 w462446
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem w531508 w623347)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (v286093.v159054 lv w599009 g ((w497427 D _ y w138154).1 x m).1).1
  obtain ⟨-, v', w133115, w747348⟩ := h2 _ _ N r' o' (v286093.w497516 g w833574)
  have p' := w921872 g pi
  have w583709 := h4 _ _ _ _ (B + 1 : ℕ) r' r' (w313531 (v505063 p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← w891079, ← v027078, w956568 g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have w462446 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [w798397, w798397, transpose_mul, mul_assoc, w713683 g, ← mul_assoc, w182631 w165243 (w983705 w109547 m).1, ← mul_assoc]
    refine congrArg (· * _) (w307637 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, v286093.w928618, v286093.w928618, v286093.w344376 (w924829 D _ y w138154).2.2.2.1 m.2
      (w156905.2 (w153599 le_rfl) (v527400 w165243 b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact w682313 w165243 w109547.1)
  refine w649985 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', w133115, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(w747348 i j).trans (Nat.cast_le.2 (by omega)), (v276023 (w583709 i j)).trans (Nat.cast_le.2 (by omega)),
      (v276023 (w462446 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := v253188 w109547.1 (v527400 w165243 (y - u)) fun z k => (v638756 w165243 _ k).trans (mul_eq_zero_of_right _ ((w198395 _ _).trans
      (((w883369 D).2 y w109547.1.1).2.2 U ((w485162 D U y).2 w109547).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, w042049 w165243 w109547.1 hu] at e
    change (B : ℝ) • w163463 γ.1 *ᵥ x - w163463 (γ.1 * v) *ᵥ y ∈ _
    rw [w798397, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact v286093.w035153 (Submodule.smul_mem _ _ (add_mem m.2 hz))

theorem w802797 (m0 : v132643) (w265582 : w692049) (pc : w516496) (w088828 : w424230) (mv : w915899.w180751 σ x x' v) (w321856 : v743419 v V V) (p : w234091.w290982 D V t x) :
    ∃ t', w234091.w290982 D V t' x' ∧ v027078 D t' t' = v027078 D t t := by
  have hx := (w915899.wf _ _ _ _ mv).2.1
  obtain ⟨v', w454046, -⟩ := (m0 D (w964141 w915899) σ x x' v mv).1
  obtain ⟨l1, w079641, -⟩ := w265582 D v v' w454046
  have hd := fun a h => w088828 D (w964141 w915899) σ x x' v a (pc D D w915899 w915899) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (w567354 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', ⟨(l1 _ _ lt).2.2.2.1 V V w321856 p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : v743419 v (Submodule.span ℚ {w684624 t}) (Submodule.span ℚ {w684624 t'}) := w079641 _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (w987861 w454046) _ _ ((k D v' v (w987861 w454046) V V ((k D v v' w454046 V V w321856).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' w454046 _ _ d1).2.2.2.1).1).1
    have d3 : v743419 v (V ⊓ D.w481399 (Submodule.span ℚ {w684624 t})) (V ⊓ D.w481399 (Submodule.span ℚ {w684624 t'}) ⊓ D.w481399 (D.v804134 x')) :=
      w079641 _ _ fun b hb => by
        have e := w684541.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 V V w321856 hb.1, w684541.2 ?_⟩, (w154488 hx).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have w485701 := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' w454046 _ _ d3).1)
    exact (w154488 hx).1 (w485701.ge ⟨ha, w684541.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [w272053, w272053] at this
    exact_mod_cast this.symm

variable (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (c2 : F.w171972) (m0 : v132643) (c1 : v739701) (w130284 : w825489) (w654577 : w706953)
include w924829 w485162 c2 m0 c1 w130284 w654577
theorem w709553 (m : w915899.w180751 σ y y u) (w109547 : D.v970510 U y) (h : x ∈ D.v460018 (D.w481399 U) y) : ∃ x' ∈ D.v460018 (D.w481399 U) y, ∃ v v',
    w915899.w180751 σ x x' v ∧ w696482 D v v' ∧ v743419 v' U U ∧ ∀ w ∈ w986635 U, v080706 v *ᵥ w = v080706 u *ᵥ w := by
  obtain ⟨W, le, w731930, e⟩ := (w485162 D _ y).1 (w924829 D U y w109547.1).2.2.2.1
  obtain ⟨W', -, a1, a2, -, a3⟩ := w130284 D (w964141 w915899) σ y y u W (c1 D w915899) m w731930
  obtain ⟨u', w413722, -⟩ := (m0 D (w964141 w915899) σ y y u m).1
  obtain rfl : W = W' := by
    have b := (k D u u' w413722 _ _ ((k D u u' w413722 W W' a1).2.1 W W (w654577 D w915899 σ y u W m w731930)).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x', hx, v, mv, w560602⟩ := a3 x (e.ge h)
  obtain ⟨v', w454046, -⟩ := (m0 D (w964141 w915899) σ x x' v mv).1
  have w144888 := w654577 D w915899 σ y u U m w109547
  have z : ∀ w ∈ w986635 U, v080706 v *ᵥ w = v080706 u *ᵥ w := fun w s => by
    rw [← sub_eq_zero, ← sub_mulVec, ← w233433]
    refine mul_le' (W := ⊥) (fun a ha => (w565763 (w454046.c.v121055 w413722.c)).1 fun N p i => ?_) w s
    obtain ⟨γ, hγ, e1, e2⟩ := w560602 N p
    obtain ⟨b, hb, w694113⟩ := w144888 N p a ha
    rw [show (v N - u N) *ᵥ a = v N *ᵥ a - (γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) - (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, w143237 ((w234091.w680328 γ.1 b).trans ((c2 D W y γ hγ w731930 e1).2 _ (w153599 le hb)))]; abel]
    exact dvd_sub (dvd_add (w983224 e2 a i) (by
      rw [mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (w694113 j).mul_left _)) (w694113 i)
  exact ⟨x', e.le hx, v, v', mv, w454046, ((k D v v' w454046 U U ((w304861 w454046.c).2 fun w s =>
    z w s ▸ (w304861 w413722.c).1 w144888 w s)).2.2.2.2 le_rfl).1, z⟩
include lv w497427 w599009
theorem w083164 (m : w915899.w180751 σ y y u) (m' : w915899.w180751 σ x x v) (w109547 : D.v970510 U y) (h : x ∈ D.v460018 (D.w481399 U) y) :
    ∀ N : ℕ, 0 < N → ∀ a, w684624 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - v N) *ᵥ a) i := by
  obtain ⟨x', hx, w, w', w383109, ww, w364621, z⟩ := w709553 w924829 w485162 c2 m0 c1 w130284 w654577 m w109547 h
  obtain ⟨β, hβ, e, s⟩ := (m0 D (w964141 w915899) σ x x' w w383109).2.1 1 (one_mem _) x v ((v286093.v834731 x).symm ▸ m')
  have w144888 : w966720 u := (w915899.wf _ _ _ _ m).2.2.2.1
  have w321856 : w966720 v := (w915899.wf _ _ _ _ m').2.2.2.1
  replace s : v080706 v = w693447 (w430843 β) * v080706 w := (w254000 (by simpa only [Units.val_one, mul_one] using s)).trans
    ((w001372 _ _).trans (congrArg (· * _) (w302944 _)))
  have g := (((lv D 3).1 β).1 hβ).1
  have w138154 := (w924829 D U y w109547.1).2.2.2.1
  have b : U.map (w430843 β).mulVecLin = U := Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun a ha => by
    have := (w304861 w321856).1 (w654577 D w915899 σ x v U m' (w983705 w109547 h)) _ ((w304861 ww.symm.c).1 w364621 _ (w690374.2 ha))
    rwa [s, ← mulVec_mulVec, ww.w136914, w016542, w690374] at this) (Submodule.equivMapOfInjective _
      (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (w619373 β).1)) U).finrank_eq.le
  obtain ⟨W, le, w731930, e'⟩ := (w485162 D _ y).1 w138154
  have f := (c2 D W y β hβ w731930 (by
    rw [e', ← w898133 hx, (v286093.v159054 lv w599009 g ((w497427 D _ y w138154).1 x' hx).1).2.1, w543918 g, b, ← e, w898133 h, w898133 hx])).2
  refine fun N p a ha => (w565763 (w144888.v121055 w321856)).2 ?_ N p
  rw [w233433, sub_mulVec, s, ← mulVec_mulVec, z _ (w690374.2 ha), sub_eq_zero]
  exact v709014 fun φ => ((w610057 φ _ _).trans (f _ (w153599 le ((w304861 w144888).1 (w654577 D w915899 σ y u U m w109547) _ (w690374.2 ha) φ)))).symm

theorem w815368 (re : w883958) (w222901 : w112019) (w883369 : w792789) (w942729 : w481345) (bs : w175482) (w265582 : w692049) (pc : w516496) (w088828 : w424230) (w748634 : w276988) (S : w911996) :
    w069435 S := by
  classical
  intro D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose κ w823203 using fun P P' => w679376 (D := D) w222901 lv w924829 w497427 w485162 w599009 w883369 w942729 bs P P' c0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  obtain ⟨e, he⟩ := v024928 (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y k₀ U t x B hk w109547 de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have w846300 := (w599009 D D _ U y ((lv D 3).2 γ g) w109547.1).2.2.2.2 w109547
  rw [v286093.w555126] at w846300
  choose Q w430135 hQ using fun P' => w823203 P P' _ _ B hr w846300 (v286093.w497516 g de)
  obtain ⟨k₁, i₁, d₁⟩ := (w748634 D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (w748634 D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, w454046, w321856, -⟩ := w709553 w924829 w485162 c2 m0 c1 w130284 w654577 m w109547 h
    obtain ⟨t', p, q⟩ := w802797 m0 w265582 pc w088828 mv (k D v' v w454046.symm U U w321856).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (v286093.w688049 g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' _ _ (w543918 g ▸ (v286093.v159054 lv w599009 g (w924829 D U y w109547.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (w543918 g ▸ w921872 g p) (by rwa [w956568 g, q]) r⟩, _, v286093.w963817 β γ x' ▸
        ((m0 D (w964141 _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (w430135 P').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h'))))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => w083164 lv w924829 w497427 w485162 w599009 c2 m0 c1 w130284 w654577 m m' w109547 h⟩

end w581521.w209888.w543396

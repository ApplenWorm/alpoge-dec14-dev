import P.M36181
import P.M45097
import P.M60673

set_option autoImplicit false
noncomputable section
namespace w837530.H.w092640
open w581521 w581521.L w175273 w175273.L w175273.w892357 Matrix
open w581521.w234091.w544874 (w426023 w900012 w133794 w939346)
open w581521.w234091.w475849 (mono v777704)
open w581521.w234091.w236753 (v153280 w326895 w608722 w423111)
open w399838 (w524132 A w265480 w733626 w224615)
open w810138 (v460876 w613553 v886128 w773707)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r R : ℕ} {B : w892357 g} {F : ℕ → ℕ}

theorem m768693 {n : ℕ} (γ : w473129 n) (U : w508236 n) : (U.map (w430843 γ).mulVecLin).map (w430843 γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show w430843 γ⁻¹ * w430843 γ = 1 from (w619373 (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem inj {n : ℕ} (γ : w473129 n) : Function.Injective (w430843 γ).mulVecLin := LinearMap.ker_eq_bot.1
  ((m768693 γ _).symm.trans (by rw [LinearMap.le_ker_iff_map.1 le_rfl, Submodule.map_bot]))

theorem w497024 {G : ℕ} (γ : w810138.w467740 G) {𝔩 w431854 : w810138.Lie G} (c : w773707 (v886128 γ.1) 𝔩 w431854) (h : 𝔩.toSubmodule ≤ Submodule.span ℚ
    {A ∈ 𝔩 | ∃ C : v460876 G ℤ, (∀ i j, |C i j| ≤ R) ∧ v886128 C = v886128 γ.1 * A * v886128 γ⁻¹.1}) :
    w431854.toSubmodule ≤ Submodule.span ℚ {A ∈ w431854 | ∃ C : v460876 G ℤ, (∀ i j, |C i j| ≤ R) ∧ A = v886128 C} := fun A hA => by
  have e : v886128 γ.1 * v886128 γ⁻¹.1 = 1 := by
    rw [← w228282.w231131, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have h1 := h ((w228282.w066414 γ c A).1 hA)
  rw [← w228282.w973586, inv_inv] at h1
  have e' : A = v886128 γ.1 * (v886128 γ⁻¹.1 * A * v886128 γ.1) * v886128 γ⁻¹.1 := by
    simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
    rw [Matrix.mul_assoc, e, Matrix.mul_one]
  rw [e']
  generalize v886128 γ⁻¹.1 * A * v886128 γ.1 = X at h1
  induction h1 using Submodule.span_induction with
  | mem X h =>
    obtain ⟨h1, C, c1, c2⟩ := h
    exact Submodule.subset_span ⟨by rw [w228282.w973586]; exact (c X).1 h1, C, c1, c2.symm⟩
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | smul t X _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ t hx

theorem v952775 {n : ℕ} (w774495 : w524132 R) (hg : g ≤ R) (hn : n ≤ R) : n.factorial * ((g + g) * (g + g) * (R * R)) ^ n ≤ A 9 R :=
  have a := w399838.w693945.ad (j := 0) w774495 hg hg
  w399838.w693945.up (w399838.w693945.v665522 (j := 4) w774495 (w399838.w693945.w249014 w774495 (w399838.w693945.v381367 hn)) (w399838.w693945.w857491 w774495 (w399838.w693945.v665522 w774495 (w399838.w693945.v665522 w774495 a a)
    (w399838.w693945.v665522 w774495 (w399838.w693945.v381367 le_rfl) (w399838.w693945.v381367 le_rfl))) (w399838.w693945.v381367 hn)))

theorem w706103 (a : w481439) (s : w753068 B R) (l : g ≤ R) {𝔩 : w810138.Lie (g + r)} (p : ∀ A ∈ 𝔩, w228282.w155687 A)
    (h : 𝔩.toSubmodule ≤ Submodule.span ℚ {A ∈ 𝔩 | ∃ C : v460876 (g + r) ℤ, (∀ i j, |C i j| ≤ R) ∧ A = v886128 C}) :
    w234091.w591806 (v504839 B 𝔩) (A 9 R) := by
  obtain ⟨b, ρ, m⟩ := w326895 B.w979631
  intro w hw
  obtain ⟨C, c1, c2⟩ := (w845916 a p).1 hw
  have w915672 := h c1
  have k : w228282.w769232 C ∈ (Submodule.span ℚ {x ∈ v504839 B 𝔩 | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ (A 9 R : ℕ)}).map B.ρ := by
    clear c1 c2
    induction w915672 using Submodule.span_induction with
    | mem C h =>
      obtain ⟨h1, Z, w617143, rfl⟩ := h
      obtain ⟨u, hu⟩ := (B.w979631.2.1 _).1 (w730766 a (p _ h1))
      obtain ⟨t, rfl⟩ := (B.w979631.2.2.1 u).2 ⟨w228282.w769232 Z, hu⟩
      refine ⟨_, Submodule.subset_span ⟨(w845916 a p).2 ⟨_, h1, hu.symm⟩, t, rfl, fun j => ?_⟩, hu⟩
      have e : v153280 ℤ b t = w228282.w769232 Z := w423111 (by rw [w608722, ← ρ]; exact hu)
      have q (t : w295602 B.w878712.n ℤ) (p : w613553 g × w613553 g) : (of (fun (p : w613553 g × w613553 g) j => b j p.1 p.2) *ᵥ t) p = v153280 ℤ b t p.1 p.2 :=
        (Finset.sum_congr rfl fun j _ => mul_comm (b j p.1 p.2) (t j)).trans (T.w107190 b t p.1 p.2).symm
      refine (T.w606759 (X := R) (M := of fun (p : w613553 g × w613553 g) j => b j p.1 p.2) (fun t z => m.inj ((Matrix.ext fun p p' =>
        (q t (p, p')).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => T.w333269 s ρ j p.1 p.2)
        (fun p => by rw [q, e]; exact w617143 _ _) j).trans (Int.ofNat_le.2 ?_)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      exact v952775 s.1.1 l s.2.1.2.1.1
    | zero => exact zero_mem _
    | add X Y _ _ hx hy => exact add_mem hx hy
    | smul t X _ hx => exact Submodule.smul_mem _ t hx
  obtain ⟨w', h1, h2⟩ := k
  exact B.w979631.1 (h2.trans c2) ▸ h1

theorem w053116 {D D' E : w063846} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {V : w508236 D.n} {X : ℕ} (o : 1 ≤ X) (h : w234091.w591806 V X) :
    w234091.w591806 (w601501 (e ∘ .inl) V) X := fun z u => by
  obtain ⟨a, b, rfl⟩ := w133794 e z
  have m : ∀ a b, w426023 e a b ∈ w601501 (e ∘ .inl) V ↔ a ∈ V := fun a b => by
    show w234091.v780494 e a b ∘ (e ∘ .inl) ∈ V ↔ _
    rw [w578995]
  let W := (Submodule.span ℚ {x ∈ w601501 (e ∘ .inl) V | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ X}).comap (w900012 ℚ e)
  have k : ∀ (a : w295602 D.n ℤ) (b : w295602 D'.n ℤ), w684624 a ∈ V → (∀ i, |a i| ≤ X) → (∀ i, |b i| ≤ X) → (w684624 a, w684624 b) ∈ W :=
    fun a b w456038 w475049 w303567 => Submodule.subset_span ⟨(m _ _).2 w456038, w426023 e a b, by rw [w939346]; rfl, (T.w527758 (|·| ≤ (X : ℤ))).2 ⟨w475049, w303567⟩⟩
  have z0 : ∀ n, w684624 (0 : w295602 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
  have w456038 : (a, 0) ∈ W := v777704 (W := W.comap (LinearMap.inl ℚ _ _)) h (fun a p r => by
    have := k a 0 p r (by simp)
    rw [z0] at this
    exact this) ((m _ _).1 u)
  have w303567 : (0, b) ∈ W := (Submodule.span_le (p := W.comap (LinearMap.inr ℚ _ _))).2 (by
    rintro _ ⟨i, rfl⟩
    have := k 0 (Pi.single i 1) (by simp [z0]) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o])
    rw [z0, show w684624 (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [w684624, Pi.single_apply]] at this
    simpa using this) ((Pi.basisFun ℚ _).mem_span b)
  have := add_mem w456038 w303567
  simp only [Prod.mk_add_mk, add_zero, zero_add] at this
  exact this

theorem w890192 (x : w037870) (w942729 : w399838.w651187.w349564) (g : w265480 F) (re : w399838.w883958 F) {E : w063846} (s : w224615 E R) {U V : w508236 E.n} {y} (n : E.w496948 U y)
    (n' : E.w496948 V y) {N N' : ℕ} (d : E.v699124 U N) (d' : E.v699124 V N') (l : N ≤ F^[5] R) (l' : N' ≤ F^[5] R) :
    ∃ m ≤ F^[7 + 1] R, E.v699124 (U ⊓ V) m := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have w109143 := (((x.lv E 3).1 γ).1 hγ).1
  have b : w524132 (F^[5] R) := le_trans s.1 (w805401 g (Nat.zero_le 5) R)
  have k : ∀ U N, E.w496948 U y → E.v699124 U N → N ≤ F^[5] R → w234091.w591806 (U.map (w430843 γ).mulVecLin) (F^[6] R) := fun U N n d l => by
    have n' := (v286093.v159054 x.lv x.w599009 w109143 n).1
    obtain ⟨v, w573381⟩ := ((x.w924829 E _ _ n').2.1 N).1 (v286093.w497516 w109143 d)
    have v0 : F (F R) * N ^ 2 ≤ F^[6] R := w173385.v512875 g s.1 (j := 5) (w399838.w693945.v665522 b (w399838.w693945.v381367 (w805401 g (m := 2) (by decide) R))
      (w399838.w693945.w857491 (j := 0) b l (w399838.w693945.w220534 b (by decide))))
    exact w234091.w006108.w487574 w573381 n' fun i => Submodule.subset_span ⟨(w573381.2 _).1, _, rfl, fun j => by
      rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
      exact ((re E _ (w173385.w899648 s (w576097 g R).le)).2.1 _ _ N v r n' w573381 j i).trans (by exact_mod_cast v0)⟩
  have s1 := ((w173385.w710186 w942729 g s (j := 6) (by decide) (k U N n d l)).2 _ (k V N' n' d' l')).1
  obtain ⟨m, m1, w066881⟩ := (w173385.w710186 w942729 g s (j := 7) (by decide) s1).1 _ (w733777 (v286093.v159054 x.lv x.w599009 w109143 n).1 (v286093.v159054 x.lv x.w599009 w109143 n').1)
  refine ⟨m, m1, ?_⟩
  have := v286093.w497516 (((x.lv E 3).1 _).1 (inv_mem hγ)).1 w066881
  rwa [← Submodule.map_inf _ (inj γ), m768693] at this

theorem w100231 (a : w481439) (tr : w432984) {γ} (i : w228282.w419489 γ) {x : B.P r} (m : x ∈ B.X r) {𝔩 w431854} (n : w228282.w496948 𝔩 x.1) (c : w773707 (v886128 γ.1) 𝔩 w431854) :
    w228282.w457948 (w431854 ⊓ o153732 g r) (w810138.v089970 γ.1 x.1) = w228282.w457948 (𝔩 ⊓ o153732 g r) x.1 := by
  obtain ⟨η, -, -, -, h⟩ := (tr g r B).1 γ i 1 (one_mem _)
  obtain ⟨l', c', e, -, h⟩ := h (𝔩, ⊥)
  obtain ⟨n', -, -, h, -⟩ := h x ⟨n, w536226 (w105584 m)⟩
  obtain rfl : w431854 = l'.1 := LieSubalgebra.ext _ _ fun A => (w228282.w066414 γ c A).trans (w228282.w066414 γ c' A).symm
  have e : l'.2 = ⊥ := e.trans (Submodule.map_bot _)
  rw [w796677 a n'.1.2.1, w796677 a (l := (𝔩, ⊥)) n.2.1] at h
  simp only [w384715, e, bot_inf_eq, w664912, add_zero] at h
  exact h

theorem w450795 (a : w481439) (d : w262357) {l : B.L r} {x} (h : w668408 l x) : B.v687841 x ∈ w398963 (w384715 l) := by
  refine w442435.ge ⟨h.2.2.2, w954870.2 ?_⟩
  have s : w228282.w642562.w886607 (⊥ : w228282.Sub r) := fun S u => by rw [(Submodule.mem_bot _).1 u]; exact isSymm_zero
  have k : w228282.w240665 ⊥ x.1 ≤ l.1 := sup_le (((a.l.w556812 g r).2.2 _ h.1.1).2.1 _ h.1.2.2) (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot _).1 u]
    simp))
  rw [w775123]
  exact w156905.2 ((w675808 a d s h.1.1).ge.trans (w203105 k)) (w958473 (w760036 h.1.1)).2.2

theorem v758432 (a : w481439) (y : w037870) (d : w262357) (tr : w432984) (w942729 : w399838.w651187.w349564) : w501718 := fun F w779923 re g r B R l x s w733344 ad sz => by
  obtain ⟨⟨γ₀, i₀, sp⟩, N, w966260, N2⟩ := sz
  have n : w496948 l x := ⟨ad.1.w831843 a.l, w115923 ad.2⟩
  have m : x ∈ B.X r := w579889 ad.1.1 ad.2.1
  obtain ⟨w009972, w109143, -, t1, t2⟩ := (tr g r B).1 γ₀ i₀ 1 (one_mem _)
  obtain ⟨l', c, e, -, t2⟩ := t2 l
  obtain ⟨n', w653472, w', md', -⟩ := t2 x n
  have w960111 : w581521.w323984 B.E.L B.E.y₀ w009972⁻¹ :=
    (((y.lv B.E 1).1 _).1 (inv_mem (((y.lv B.E 1).1 _).2 ⟨w109143, fun i j => by simp⟩))).1
  obtain ⟨f1, f2, -⟩ := w997254 a d n'
  have fx : ∀ z ∈ B.X r, v089970 w009972⁻¹ (B.v687841 (v481252 γ₀ 1 z)) = B.v687841 z := fun z u => by rw [(t1 z u).2, w173385.w465623]
  obtain ⟨u1, w780697, w991243⟩ := v286093.v159054 y.lv y.w599009 w960111 f1
  have u4 := v286093.w035153 (γ := w009972⁻¹) (w450795 a d (w653472 ad))
  rw [fx x m] at u1 w780697 w991243 u4
  have ul : (w384715 l').map (w430843 w009972⁻¹).mulVecLin ≤ l.2 := (Submodule.map_mono (inf_le_left.trans e.le)).trans (m768693 w009972 _).le
  have w302158 := s.2.2.1
  have w733006 := (w578466 B.w938532).w831843 n'.2.1 (V := v504839 B l'.1) (by rw [w775123]; exact (w015639 a d n'.1).1)
  obtain ⟨N', w064955, M2⟩ := (w173385.w710186 w942729 w779923 w302158 le_rfl (w053116 B.e (le_trans (by decide) (le_trans w302158.1 (w805401 w779923 (Nat.zero_le 4) R)))
    (mono (w706103 a s (Nat.le_of_add_right_le w733344) n'.1.2.1 (w497024 γ₀ c sp)) ((w779923.le R).trans (w805401 w779923 (m := 1) (by decide) R))))).1 _ w733006
  obtain ⟨k, w456038, w475049⟩ := w890192 y w942729 w779923 re w302158 n'.2 w733006 (e ▸ v286093.w497516 w109143 N2) M2 (w966260.trans (w805401 w779923 (Nat.zero_le 5) R)) w064955
  refine ⟨(w384715 l').map (w430843 w009972⁻¹).mulVecLin, ⟨ad.1, u1.1, u1.2.1, u4⟩, Set.ext fun z => ⟨fun h => ⟨h.1, w208748 ul h.2⟩, fun h => ⟨h.1,
    w780697.le ⟨_, f2 _ (w'.le ⟨z, h, rfl⟩), fx z (w579889 h.1.1 h.2.1)⟩⟩⟩,
    ⟨k, w456038.trans (w805401 w779923 (n := 99) (by decide) R), v286093.w497516 w960111 w475049⟩, fun γ i η o z w622489 w617143 w020316 => ?_⟩
  obtain ⟨𝔩, c₁⟩ := w228282.w648601 a.G γ l.1
  obtain ⟨p1, -, p2, -⟩ := (w228282.w120770 a.G a.l i c₁).2.2 x.1 m.1
  obtain ⟨w087246, w105579, w358612⟩ := v286093.v159054 y.lv y.w599009 (((y.lv B.E 3).1 η).1 o).1 u1
  rw [p2] at w617143 ⊢
  rw [w105579] at w020316 ⊢
  obtain ⟨r1, r2, -⟩ := (a.l.w077218 g r _ _ (p1 n.1)).2.1 _ w617143
  obtain ⟨w080042, w773159⟩ := (y.w497427 _ _ _ w087246).1 _ w020316
  refine ⟨(𝔩, _), ⟨r1, w080042⟩, ?_, Set.ext fun w => ?_⟩
  · rw [w796677 a (l := (𝔩, _)) r1.2.1, ← md', w796677 a n'.1.2.1]
    exact add_le_add ((w500814 a (p1 n.1) w617143).trans ((w100231 a tr i m n.1 c₁).trans (w100231 a tr i₀ m n.1 c).symm)).le
      ((w177861 inf_le_left).trans (w773159.trans (w358612.trans w991243)).le)
  · have w126696 := v286093.w898133 (D := B.E) w020316.2
    exact ⟨fun h => ⟨w579889 h.1.1 h.2.1, r2.le h.1, w126696.le h.2⟩, fun h => ⟨r2.ge h.2.1, w126696.ge h.2.2⟩⟩
end w837530.H.w092640

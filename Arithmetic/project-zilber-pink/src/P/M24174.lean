import P.M36181
import P.M35156
import P.M34072
import P.M77963
import P.M88954
import P.M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w837530.H.w545025
open Matrix w581521 w581521.L w581521.w234091.w006108 w399838 w399838.K
open w810138 (w478944)
variable {D H : w063846} {U : w508236 D.n} {R R' : ℕ}

theorem w788870 (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, fun i => w060607.w758391 (h.2.2 i) l⟩
theorem w100788 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : w295602 D.n ℝ} {W : Set (w295602 D.n ℝ)} (w592866 : D.Sub U) (w : W ⊆ D.X)
    (lie : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (w510753 : LinearMap.range φ.mulVecLin = D.w107538 U) (hz : z ∈ w398963 (U ⊓ D.w481399 U))
    (im : (fun x => w343542 φ *ᵥ x + z) '' H.X = W) : ad D.L ℝ z * w343542 φ = 0 ∧ ∀ (H' : w063846) β β', H'.Hom H β → H.Hom H' β' → β * β' = 1 →
      w399838.w271790 H' D (φ * β) z ∧ (fun x => w343542 (φ * β) *ᵥ x + z) '' H'.X = W := by
  have c : ad D.L ℝ z * w343542 φ = 0 := Matrix.ext_of_mulVec_single fun i => by
    have m : w343542 φ *ᵥ Pi.single i 1 ∈ w398963 ((⊤ : w508236 H.n).map φ.mulVecLin) := (w211200 φ).ge ⟨_, w889875, rfl⟩
    rw [Submodule.map_top, w510753] at m
    rw [← mulVec_mulVec, w605519, zero_mulVec, w796401.1 (w442435.le hz).2 _ (v286093.w627527 (Submodule.span_le.2 (by
      rintro _ ⟨x, a, x', b, rfl⟩; exact w592866 x a x' b)) m), neg_zero]
  have le : D.v804134 z ≤ U ⊓ D.w481399 U := sInf_le ⟨fun x a x' b => by rw [w860166.1 b.2 x a.1]; exact zero_mem _, hz⟩
  refine ⟨c, fun H' β β' h h' e => ?_⟩
  have i : (fun x => w343542 (φ * β) *ᵥ x + z) '' H'.X = W := by
    rw [← im]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨w343542 β *ᵥ x, h.2 x m, by simp only [w932100, mulVec_mulVec]⟩
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨w343542 β' *ᵥ x, h'.2 x m, by simp only [mulVec_mulVec, ← w932100, Matrix.mul_assoc, e, Matrix.mul_one]⟩
  refine ⟨⟨fun x => ?_, ⟨by rw [w932100, ← Matrix.mul_assoc, c, Matrix.zero_mul], Submodule.span_eq_bot.2 ?_⟩,
    fun x m => w (i.le ⟨x, m, rfl⟩)⟩, i⟩
  · rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, lie, mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨x, a, x', b, rfl⟩
    exact w860166.1 (le b).2 x (le a).1

variable {F : ℕ → ℕ} {S : w911996} (g : w265480 F)
include g
theorem w373349 (nm : w451509 F S) {α z} (sh : w224615 H R) (sd : w224615 D R) (a : w599178 R α) (b : w436018 ℝ R z) (m : w399838.w271790 H D α z) :
    w671894 (F^[9] R) fun p => ∃ x ∈ (fun x => w343542 α *ᵥ x + z) '' H.X, w478944 ((S.C D).θ 3 x) p := by
  have l : v080436 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have : w219439 (w601798 g sd.1) ((S.C H).r 3) 1 := ⟨(nm.nm H 3 R sh l).r⟩
  have : w219439 (w601798 g sd.1) ((S.C D).r 3) 1 := ⟨(nm.nm D 3 R sd l).r⟩
  have : w219439 (w601798 g sd.1) (F R) 1 := ⟨le_rfl⟩
  have := w126738.w601798 v783589.w303121 g sd.1
  have d := nm.w779923 H D α z 3 3 R sh sd l l a b m
  have e (p) : (∃ x ∈ (fun x => w343542 α *ᵥ x + z) '' H.X, w478944 ((S.C D).θ 3 x) p) ↔
      ∃ q, w547025 H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (w343542 α *ᵥ y + z)) (q, p) :=
    ⟨by rintro ⟨_, ⟨x, m, rfl⟩, t, n, rfl⟩; exact ⟨_, x, m, 1, t, one_ne_zero, n, rfl⟩,
      fun ⟨_, x, m, _, t, _, n, e⟩ => ⟨_, ⟨x, m, rfl⟩, t, n, congrArg Prod.snd e⟩⟩
  simp only [e]
  generalize w547025 H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (w343542 α *ᵥ y + z)) = G at d
  exact ((w673381.ex (S := fun _ p q => G (q, p)) (h := (w673381.v376620 (s := w601798 g sd.1) d).comp _ (fun p : _ × _ => (p.2, p.1)) _)).up
    (j := 9) (by decide)).h
theorem v749107 (w309973 : w276988.w775187 F) (sd : w224615 D R) {y n v} (a : D.w668408 U y) (p : D.v547096 U n v) (hn : n ≤ R) (w573381 : ∀ i j, |v i j| ≤ R) :
    ∃ y', D.w668408 U y' ∧ w436018 ℝ (F^[10] R) y' := by
  have : w387423 (w601798 g sd.1) D 0 := ⟨sd⟩
  have : w219439 (w601798 g sd.1) n 0 := ⟨hn⟩
  have : w219439 (w601798 g sd.1) (F R) 1 := ⟨le_rfl⟩
  have hh (i j) : w219439 (w601798 g sd.1) (v i j).natAbs 0 := .v146156 (w573381 i j)
  have : w673381 w309952 (w601798 g sd.1) (fun _ (p : w295602 D.n ℝ × Unit) => p.1 ∈ D.X) 3 :=
    ((w673381.v376620 (s := w601798 g sd.1) (w309973 D R (F R) sd le_rfl).2.1).comp _ (fun p : _ × Unit => p.1) _).up (by decide)
  obtain ⟨y', ⟨m, e⟩, b⟩ := (w276988.w577477 ((w601798 g sd.1).w774495 9) (o097893 (w601798 g sd.1) _ 9)
    (S := fun x => x ∈ D.X ∧ v.map (Int.cast : ℤ → ℝ) *ᵥ x = (n : ℝ) • x) (w402775 (w601798 g sd.1) 9) ⟨a.1, w042049 p (w115923 a) a.2.2⟩).1
  exact ⟨y', ⟨m, a.2.1, ((w398963 U).smul_mem_iff (v918797 p).ne').1 (e ▸ v527400 p y')⟩, fun i => w060607.w758391 (b i)
    ((w349825 g (n := 1) (by decide) _).trans ((w601798 g sd.1).v639272 9).ge)⟩
theorem v537254 (w582664 : w387654) (nm : w451509 F S) (sub : w424436.w287672 F) (w309973 : w276988.w775187 F) (sd : w224615 D R) {y n v} (a : D.w668408 U y) (p : D.v547096 U n v)
    (hn : n ≤ R) (w573381 : ∀ i j, |v i j| ≤ R) : w671894 (F^[29] R) fun z => ∃ x ∈ D.v460018 U y, w478944 ((S.C D).θ 3 x) z := by
  obtain ⟨y', a', b⟩ := v749107 g w309973 sd a p hn w573381
  rw [show D.v460018 U y = D.v460018 U y' from Set.ext fun x => and_congr_right fun _ =>
    ((w398963 U).sub_mem_iff_left a.2.2).trans ((w398963 U).sub_mem_iff_left a'.2.2).symm]
  obtain ⟨H, φ, rk, lie, w510753, z, im⟩ := w582664 D U y' a'
  obtain ⟨c, k⟩ := w100788 (W := D.v460018 U y') a.2.1 (fun _ => And.left) lie w510753 z im
  have w833695 : w424436.w496833 R U := w487574 p (w115923 a) fun i => Submodule.subset_span ⟨(p.2 _).1, fun j => by
    rw [w684624, show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact w060607.w511838 (w573381 j i) (le_trans (by decide) sd.1)⟩
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (w601798 g sd.1).up l
  have s1 := w788870 sd (u (Nat.zero_le 10))
  obtain ⟨H', β, β', φ', w674330, w399631, e1, -, w253539, sh, w942729, e, -⟩ := sub D H (F^[10] R) φ y' ⟨s1.1, s1.2.1⟩ rk lie
    (w510753 ▸ w424436.w496833.mono (u (i := 2) (by decide)) (w424436.w542701.w739747 g ⟨sd.1, sd.2.1⟩ w833695)) (fun i => b (i, ())) c
  rw [← Function.iterate_succ_apply' F] at sh w942729
  obtain ⟨m, w⟩ := k H' β β' w674330.2.2 w399631.2.2 e1
  have q : w599178 (F^[11] R) (φ * β) := e ▸ fun i j => P.w174985 (Int.castRingHom ℚ) (w942729 i j)
  rw [show w343542 φ *ᵥ H.y₀ = w343542 (φ * β) *ᵥ H'.y₀ by rw [w932100, ← mulVec_mulVec, ← w253539]; rfl] at m w
  generalize φ * β = α at m w q
  have : w387423 (w601798 g sd.1) H' 11 := ⟨sh⟩
  have : w779472 ℝ (w601798 g sd.1) y' 10 := ⟨b⟩
  have := w779472.v728589 (s := w601798 g sd.1) (j := 11) q
  rw [← w, show 29 = 9 + 20 from rfl, Function.iterate_add_apply]
  exact w373349 g nm (w788870 sh (u (by decide))) (w788870 sd (u (Nat.zero_le _))) (fun i j => w060607.w758391 (q i j) (u (by decide)))
    (K.v015092 (w601798 g sd.1) 20) m
theorem w854348 (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (w599009 : w581521.F.w997614) (w582664 : w387654) (nm : w451509 F S) (re : w399838.w883958 F) (sub : w424436.w287672 F) (w309973 : w276988.w775187 F) :
    w726542 F^[33] S := fun D R sd U y a ⟨n, hn, d⟩ => by
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (w601798 g sd.1).up l
  obtain ⟨γ, hγ, q⟩ := (re D R sd).1 y a.1
  have t {γ} (m : γ ∈ D.w499190 3) := (((lv D 3).1 γ).1 m).1
  obtain ⟨o, w, -⟩ := v286093.v159054 lv w599009 (t hγ) (w115923 a)
  obtain ⟨v, p⟩ := ((w924829 D _ _ o).2.1 n).1 (v286093.w497516 (t hγ) d)
  have : w219439 (w601798 g sd.1) n 0 := ⟨hn⟩
  have : w219439 (w601798 g sd.1) (F (F R)) 2 := ⟨le_rfl⟩
  have k := v537254 g w582664 nm sub w309973 (w788870 sd (u (Nat.zero_le 4))) (y := v089970 γ y) ⟨o.1, o.2.1, (w211200 _).ge ⟨y, a.2.2,
    congrFun (v286093.w555126 γ) y⟩⟩ p (hn.trans (u (Nat.zero_le 4))) fun i j =>
      ((re D _ (w788870 sd (u (Nat.zero_le 1)))).2.1 _ _ n v q o p i j).trans (by exact_mod_cast o097893 (w601798 g sd.1) (F (F R) * n ^ 2) 4)
  rw [← Function.iterate_add_apply, ← w] at k
  suffices i : ∀ z, (∃ x ∈ v089970 γ '' D.v460018 U y, w478944 ((S.C D).θ 3 x) z) ↔ ∃ x ∈ w581521.w059429 (D.w499190 3) (D.v460018 U y), w478944 ((S.C D).θ 3 x) z from
    fun _ _ _ _ e h => (i _).1 (k _ _ _ _ e ((i _).2 h))
  refine fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, m, rfl⟩, r⟩
    exact ⟨_, ⟨γ, hγ, x, m, rfl⟩, r⟩
  · rintro ⟨_, ⟨δ, hδ, x, m, rfl⟩, s, s0, rfl⟩
    obtain ⟨r, w575353, e⟩ := (((S.C D).base 3 (by decide) dvd_rfl).1.sep _ ((t hγ).2.le ⟨x, m.1, rfl⟩) _ ((t hδ).2.le ⟨x, m.1, rfl⟩)).2
      ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), by rw [← v286093.w963817, inv_mul_cancel_right]⟩
    exact ⟨_, ⟨x, m, rfl⟩, s * r, mul_ne_zero s0 w575353, by rw [e, smul_smul]⟩
omit g
theorem w340529 (x : w175273.w037870) : w740424 := fun w582664 _ _ g nm re sub w309973 D R sd U y a d =>
  P.w377051 (w854348 g x.lv x.w924829 x.w599009 w582664 nm re sub w309973 D R sd U y a d) ((w601798 g sd.1).up (i := 33) (j := 99))
end w837530.H.w545025

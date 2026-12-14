import P.M68704
import P.M01032
import P.M64255
import P.M82393

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix w174642.B Module
open w810138 (v460876 w300491 w613553 w467740 w238469 w499241 w040329 v886128 toR w217070)
open v747052 in
theorem v959090 (w207706 : w931733) (w924829 : F.w311857) (m0 : v132643) (k : K) (w130284 : w825489) (w159225 : w628073) {D D' : w063846} {T : w494702 D} {T' : w494702 D'} {σ U α y u y₁ v}
    (pa : Pair T T') (r : w287700 D D' U α y y₁) (m : T.w180751 σ y y u) (m' : T'.w180751 σ y₁ y₁ v) : w693517 u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pa
  obtain ⟨g1, -, w731638⟩ := w159225 D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ y₁ v m').1
  have mp := (i σ _ _ fun N => w283160 e (u N) (v N)).2 ⟨y, y, u, y₁, y₁, v, m, m', rfl, rfl, fun _ _ => w608540⟩
  have c := w566471.w299835 w207706 w924829 m0 k w130284 co mp (((w731638 U α G g).2.2 y y₁).2 r)
  rw [w304861 (P.wf _ _ _ _ mp).2.2.2.1, w462775] at c
  refine (w665648 w.c w'.c).2 fun z a => And.right (a := v080706 u *ᵥ z ∈ w986635 U) ?_
  rw [← w777832 g, ← w560952]
  exact c _ ((w777832 g).2 ⟨a, rfl⟩)

theorem w288154 (w207706 : w931733) (w924829 : F.w311857) (m0 : v132643) (k : K) (w130284 : w825489) (w159225 : w628073) (sp : w833556) (w942729 : w334258) (w603763 : w418758) : w418758.w818452 := by
  rintro S D g U ρ σ y u τ v ⟨r1, r2, w080042, w773159, r, w126696, w884570⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := w326895 s
  obtain ⟨T, t, ex⟩ := w942729 g E _ π s
  obtain ⟨w, w383109, a⟩ := ex σ τ τ v m' c
  obtain ⟨l, hl⟩ := (v153280 ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.w843041)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, v153280 ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.w246833 (w773159 x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ w398963 U, v153280 ℝ b (w343542 α *ᵥ z) = r z := fun z => w579117 (f := v153280 ℝ b ∘ₗ (w343542 α).mulVecLin) fun x p => by
    rw [w126696, ← e x p, w746477, w149188]; rfl
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := v959090 w207706 w924829 m0 k w130284 w159225 (α := α) (w603763 g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.w843041 (by rw [h.w059037, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (w773159 x p).2 x' p']),
      h.w843041 (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : w729349 x ∈ w398963 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← w884570 _ o, h.w059037, w149188, e' _ o, h.w040329 τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m w383109
  obtain ⟨u', wf, -⟩ := (m0 D (w964141 (S.C D)) σ y y u m).1
  refine ⟨d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · refine w810138.w047994.w944662 (a N o (A₀ *ᵥ x) A _ (by rw [hA, w216588 eA, map_smul, e _ p]) (w608722 _))
      (w810138.w047994.w904567 ?_ (w810138.w047994.w696348 _ _))
    obtain rfl : B = v153280 ℤ b (B₀ *ᵥ x') := w423111 (by rw [hB, w608722, w216588 eB, map_smul, e _ p'])
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.w555095 N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, w845736, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end w581521.w234091.w236753

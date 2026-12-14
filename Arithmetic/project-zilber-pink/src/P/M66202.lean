import P.M35414

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E.w344946 w581521.Top.U Module Filter Topology w581521.w234091
open w581521.E.w590302 hiding w600122 w101144
open scoped w581521.E.w590302
open E (w870640 v419327 w625294 v734540 w265173)
open W (w039537 w748115 v699051)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : w148367 n} {S : w911996}
abbrev w075445 (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* w564480 l := algebraMap ℚ_[l] (w564480 l)
omit [Fact l.Prime] in
theorem w528135 (α : w892880 m n ℚ) (β : w892880 n r ℚ) (y : w295602 r ℝ) : w039537 (α * β) y = w039537 α (w039537 β y) :=
  (congrArg (· *ᵥ y) (w932100 α β)).trans (mulVec_mulVec _ _ _).symm
omit [Fact l.Prime] in
theorem w009614 (γ : w473129 n) (y : w295602 n ℝ) : w039537 (w692049.w277309 γ.1) y = v089970 γ y := congrArg (· *ᵥ y) (E.w541783.w877267 γ)
omit [Fact l.Prime] in
theorem w882432 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {g : w427199 n K} (h : Lie.v298013 L g) : Lie.v298013 L (g.map f) :=
  ⟨h.1.map f.mapMatrix, w473014 f h.2⟩
omit [Fact l.Prime] in
theorem v449048 {K : Type} [Field K] {g : w427199 n K} (h : Lie.v298013 L g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ Lie.v298013 L g⁻¹ :=
  have d := (isUnit_iff_isUnit_det g).1 h.1
  ⟨mul_nonsing_inv g d, nonsing_inv_mul g d, .of_mul_eq_one _ (nonsing_inv_mul g d), w954675.v308409 h.2 (mul_nonsing_inv g d)⟩
omit [Fact l.Prime] in
theorem w145016 {D₀ D : w063846} {ι N N' X X'} (h : w748115 D₀ D ι N X) (a : N ≤ N') (b : X ≤ X') : w748115 D₀ D ι N' X' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans a, q.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 b), h.2.2.2.2.2⟩
variable {D : w063846} {U₀ 𝔱 : w508236 D.n} {x y : w295602 D.n ℝ} {k : w870640} {p E : ℕ} {v : w692049.w793557 p} {w : ℕ → w473129 D.n} {W : w427199 D.n ℚ_[l]}
  {ε : w427199 D.n (w564480 l)}
omit [Fact l.Prime] in
theorem w416266 (w317680 : w001289) (C : D.v410370) {γ : w473129 D.n} (h : γ ∈ D.w499190 3) (z : w427199 D.n ℤ) (q : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z)
    (N : ℕ) (p : 0 < N) : w217210 N (γ.1 * z) (z * γ.1) :=
  w317680 D C _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => w608540⟩) z q N p
theorem w438927 (h : ∀ j, w j ∈ D.w499190 3 ∧ w217210 (l ^ j) (w j).1 (w (j + 1)).1) (t : w642718 (fun j => (w j).1) W) : w490593 D.L W := by
  obtain ⟨W', t'⟩ := w711710 (l := l) (x := fun j => (w j)⁻¹.1) fun j => by
    have := w587449 (w587449 (w608540 (A := (w j)⁻¹.1)) (h j).2) (w608540 (A := (w (j + 1))⁻¹.1))
    rw [Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact w125699 this
  exact w743056 (t.v080706 fun j a => (((w229411 D 3).1 _).1 (h j).1).1.1 a ▸ w608540)
    (((t'.mul t).eq (.const 1) fun j => (w j).inv_mul ▸ w608540).trans w460459) t.w236842 t'.w236842
theorem w770763 (h : w342987 S U₀ y k v E x w 𝔱 W) : w642718 (fun j => (w j).1) W := h.lim.congr fun _ => w112189 _
theorem w219975 (h : w342987 S U₀ y k v E x w 𝔱 W) : w490593 D.L W := w438927 (fun j => ⟨(h.w265582 j).1, (h.w265582 j).2.1⟩) (w770763 h)
theorem w245424 (w317680 : w001289) (h : w342987 S U₀ y k v E x w 𝔱 W) : w900565 D W :=
  w082931 (w770763 h) fun z q j => w416266 w317680 (S.C D) (h.w265582 j).1 z q _ (v023688 j)
omit [Fact l.Prime] in
theorem w876037 (h : w926680.v782114 D) : v699051 D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.cut.w996675.1
theorem w585913 {V : Set (w295602 D.n ℚ_[l])} {N : w579530 D.n (w564480 l)} (h : ∀ a ∈ V, ε *ᵥ (w075445 l ∘ a) ∈ N) : v324100 ε V ≤ N :=
  Submodule.span_le.2 fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem w776610 {V : Set (w295602 D.n ℚ_[l])} {a} (h : a ∈ V) : ε *ᵥ (w075445 l ∘ a) ∈ v324100 ε V := Submodule.subset_span ⟨a, h, rfl⟩
theorem w649859 (c : ε ∈ v325187 D.L (w564480 l)) (e : D.w481399 𝔱 = 𝔱) (h : Lie.v298013 D.L W) {a} (m : a ∈ v324100 ε (W.mulVec '' (w827376 '' (𝔱 : Set _)))) :
    (W.map (w075445 l))⁻¹ *ᵥ a ∈ Submodule.span (w564480 l) (w972854 (w564480 l) '' (𝔱 : Set _)) := by
  rw [← mulVecLin_apply, ← Submodule.mem_comap]
  refine w585913 ?_ m
  rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
  rw [Submodule.mem_comap]
  obtain ⟨-, i, a'⟩ := v449048 (w882432 (w075445 l) h)
  rw [← e]
  refine w422026 fun t' u' => ?_
  rw [← one_mulVec (w972854 _ t'), ← i, ← mulVec_mulVec, mulVecLin_apply, ← w954675.w059037 a'.2, ← w845727 c, w101144, ← w954675.w059037 (w882432 (w075445 l) h).2,
    show w075445 l ∘ w827376 t = _ from w055028 _ t, w824640, w172034, w860166.1 (e.ge u) t' u', show w972854 (w564480 l) 0 = 0 from funext fun _ => Rat.cast_zero,
    mulVec_zero, mulVec_zero, mulVec_zero]

theorem w856440 (S : w911996) : w642215 S := by
  intro w187560 w744033 w969577 loc w774944 w511153 w232229 w959335 D₀ U₀ y k l _ ε w996693 cr mt w544947 w919495 pr w203660 I
  obtain ⟨k', p, v, E, x, w, 𝔱, W, w206272, a, ⟨a0, a1⟩, st, le, nz, w702372, l1, w582664, ht, w382937⟩ := w744033 D₀ U₀ y k l ε w996693 cr mt w544947 w919495 pr
  refine or_iff_not_imp_left.2 fun ne => ?_
  have c := w327887.2 pr.2.1
  have kw := (w219975 st).1
  obtain ⟨h, w643958, hl⟩ := w969577 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 w206272 (lt_of_le_of_ne (l1.trans inf_le_left) fun e => ne (w770325 c pr.1 pr.2.2 nz
    (w702372.trans_eq e) fun x => (l1 (e.ge ⟨x, rfl⟩)).2)) a (w702372 a0) w582664 (fun e => nz (le_bot_iff.1 (w702372.trans_eq e)))
    (w361809 st.pt.2.2.1 st.pt.2.2.2 (w882432 (w075445 l) kw) (w649859 c st.pt.2.2.2 kw a1)) w382937
  refine ⟨w206272, a, h, w643958, w702372, l1.trans inf_le_right, a0, ht, hl, fun pa => ?_⟩
  obtain ⟨D, ι, ε', t, W', 𝔥, 𝔰, h', Z, w180261, w883369, gen⟩ := loc D₀ U₀ y k' l p v E x w 𝔱 W st ε w206272 a h w643958 pr (le ▸ ⟨a0, a1⟩) (le ▸ nz)
    (le ▸ ne) (le ▸ w702372) (le ▸ w702372.trans (l1.trans inf_le_right)) hl pa
  obtain ⟨M, m1, w066881, w894543, w258653⟩ : ∃ M, M ∣ 15 ∧ 3 ≤ M ∧ M.Coprime l ∧ 3 ∣ M * l := by
    by_cases e : l = 3
    · exact ⟨5, by decide, by decide, by rw [e]; decide, by rw [e]; decide⟩
    · exact ⟨3, by decide, le_rfl, (Nat.coprime_primes Nat.prime_three Fact.out).2 (Ne.symm e), dvd_mul_right _ _⟩
  obtain ⟨w942729, ⟨X₀, w910061⟩, pl, -⟩ := w180261.w910061
  have sl : Top.w976102 D₀ := let ⟨_, E, p, a, _⟩ := w996693; ⟨E, p, a⟩
  obtain ⟨c₀, r, z, hw⟩ := w187560 D₀ cr D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := hw D ι (X₀ + 3) 3 w942729 le_rfl (w145016 w910061 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨-, t1, t2, w823203, w748634, -⟩ := w180261.w248306
  obtain ⟨c₁, hz⟩ := w959335 D l M ε' w942729 w066881 w894543 w258653 pl Z w₀ _ _ _ em (w774944 D l M ε' w942729 w066881 w894543 w258653 pl (.inr ⟨D₀, ι, X₀, sl, w910061⟩) w883369)
    (t1 Z (.inr t2)).1 w823203 w748634
  obtain ⟨c₂, he⟩ := w232229 D₀ D ι sl cr
  obtain ⟨k₂, w456038, w475049, hc⟩ := w511153 D₀ U₀ y k' l p v E x w 𝔱 W st D ι ε' t W' 𝔥 𝔰 h' Z M w180261 m1 w066881 w894543 w258653
  have w761905 := w445133 st.pt.1 w456038 w475049.2.1
  have w899098 := w445133 st.pt.2.1 w456038 w475049.2.1
  obtain ⟨η, hy⟩ := w302272 w761905
  obtain ⟨η', hx⟩ := w302272 w899098
  obtain ⟨X, xl, Γ, N, j, A, B, d, α₀, u₀, s0, lv, w269440, w962180, w085426, w578466, w128421, w321856⟩ := hc ((c₂ + 1) * c₁ + c₂)
    (max (max η η') (finrank ℚ k₂ + E + p))
  rw [ge_iff_le, max_le_iff, max_le_iff] at xl
  have w838305 : 2 ≤ X := s0.2.2.2.1
  obtain ⟨w', f, wl, w357546, w001209, fa⟩ := he X Γ N _ A k₂ _ y p v E d s0 lv w269440 (by
      rintro b (rfl | rfl)
      exacts [w312557 (st.w265582 _).1 w899098 (w671160 hx xl.1.2), ⟨w761905, w671160 hy xl.1.1⟩]) w475049 xl.2
    (Nat.Coprime.mul_left (st.w996675.2.2.2.2.coprime_mul_right_right).symm (st.w996675.2.2.2.2.coprime_mul_left_right.symm.pow_left j))
    (st.w265582 j).2.2 w962180 w085426 (lt_of_le_of_lt (by gcongr <;> [linarith; omega]) w578466)
  have := hz _ w' f B (gen M w066881 w894543 α₀ u₀) w357546 w001209 fun s α u b w962180 => by
    obtain ⟨γ, g, β, m, e⟩ := w321856 s α u b w962180
    obtain ⟨_, _, -, -, q⟩ := s0.2.2.2.2.2.2
    rw [← w528135, ← Matrix.mul_assoc, e, w528135, w009614, w357546.2 γ g _ ((q β (Finset.mem_insert_of_mem m)).1.2.2.2.1 y w761905.1), fa β m,
      mul_zero]
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have w223984 : (1 : ℝ) ≤ (N + X + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have y2 : (w' : ℝ) ≤ (N + X + 2) ^ c₂ := wl.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  refine w128421.not_ge ((show (l : ℝ) ^ B ≤ (w' + 2) ^ c₁ by exact_mod_cast this).trans ?_)
  rw [pow_add, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (le_mul_of_one_le_right (by positivity) w223984)
  rw [pow_succ]
  nlinarith
end w581521.E7

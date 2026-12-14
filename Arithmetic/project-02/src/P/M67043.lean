import P.M09808
import P.M50120

namespace w439130.w902588.Pair.w228265

open Module

section Rank
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem w433295 (f : V →ₗ[k] V') (S : Submodule k V) [FiniteDimensional k S] :
    finrank k (S.map f) + finrank k (LinearMap.ker f ⊓ S : Submodule k V) = finrank k S := by
  have h1 := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h1
  have h2 : (LinearMap.ker (f.domRestrict S)).map S.subtype = LinearMap.ker f ⊓ S := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h1

theorem w664746 (f : V →ₗ[k] V') {T W : Submodule k V} [FiniteDimensional k W]
    (h : T ≤ W) :
    finrank k (W.map f) + finrank k T ≤ finrank k W + finrank k (T.map f) := by
  have : FiniteDimensional k T := Submodule.finiteDimensional_of_le h
  have hW := w433295 f W
  have hT := w433295 f T
  have : FiniteDimensional k (LinearMap.ker f ⊓ W : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hm := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) h)
  omega

end Rank

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem w372323 (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.fst k F F') = V.map (LinearMap.fst k F F') ^ n :=
  Submodule.map_pow V (AlgHom.fst k F F') n

theorem w058335 (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.snd k F F') = V.map (LinearMap.snd k F F') ^ n :=
  Submodule.map_pow V (AlgHom.snd k F F') n

theorem w001941 (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.fst k F F') =
      V.map (LinearMap.fst k F F') * W.map (LinearMap.fst k F F') :=
  Submodule.map_mul V W (AlgHom.fst k F F')

theorem w052375 (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.snd k F F') =
      V.map (LinearMap.snd k F F') * W.map (LinearMap.snd k F F') :=
  Submodule.map_mul V W (AlgHom.snd k F F')

theorem w975769 {X : Frame k F} {X' : Frame k F'} {g : ℕ} {U V : Submodule k (F × F')}
    (w513829 : w552288 X X' g U) (h : V ≤ U) : w552288 X X' g V :=
  ⟨w513829.w236986, w513829.w560302, h.trans w513829.le, fun u hu => w513829.inj u (h hu)⟩

theorem w730255 [w030724 k F] (hL : w325526) {X : Frame k F} {X' : Frame k F'} {g : ℕ}
    {U : Submodule k (F × F')} (w513829 : w552288 X X' g U) : FiniteDimensional k U := by
  have : FiniteDimensional k (X.R 2 0) := hL.w581873 k F _
  let f : U →ₗ[k] X.R 2 0 := ((LinearMap.fst k F F').domRestrict U).codRestrict (X.R 2 0)
    fun u => (w513829.le u.2).1
  refine Module.Finite.of_injective f ?_
  intro u v huv
  have h1 : (u : F × F').1 = (v : F × F').1 := congrArg Subtype.val huv
  have h2 := w513829.inj ((u : F × F') - v) (U.sub_mem u.2 v.2) (Or.inl (by simp [h1]))
  exact Subtype.ext (sub_eq_zero.mp h2)

theorem v478784 (hS : v155653) [w030724 k F] [w030724 k F'] {X : Frame k F} {X' : Frame k F'} {g : ℕ} :
    ∀ (a : ℕ) (U : Submodule k (F × F')) (E : v211053 k F) (E' : v211053 k F'), w552288 X X' g U →
      finrank k U = 2 * g + 1 + a → U.map (LinearMap.fst k F F') ≤ w169090 k E →
      v810589 (U.map (LinearMap.snd k F F')) E' →
      ∃ V ≤ U, ∃ E₁ : v211053 k F, finrank k V = 2 * g + 1 ∧ E₁.v957260 + a = E.v957260 ∧
        V.map (LinearMap.fst k F F') ≤ w169090 k E₁ ∧ v810589 (V.map (LinearMap.snd k F F')) E' := by
  intro a
  induction a with
  | zero => exact fun U E E' _ hU hE w745764 => ⟨U, le_rfl, E, by simpa using hU, by simp, hE, w745764⟩
  | succ a ih =>
    intro U E E' w513829 hU hE w745764
    obtain ⟨U₁, hU₁, E₁, hd, w795580, w371426, w393814⟩ := hS k F F' X X' g U w513829 (by omega) E E' hE w745764
    obtain ⟨V, hV, E₂, h1, h2, h3, h4⟩ := ih U₁ E₁ E' (w975769 w513829 hU₁) (by omega) w371426 w393814
    exact ⟨V, hV.trans hU₁, E₂, h1, by push_cast; omega, h3, h4⟩

theorem w391472 [w030724 k F] (hL : w325526) (A B : v211053 k F) :
    w169090 k A * w169090 k B ≤ w169090 k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf h hh
  rw [hL.w335429 k F] at hf hh ⊢
  intro P
  exact P.w826404 (by rw [Finsupp.add_apply]; omega) (P.w058150 hL.w633397 (hf P) (hh P))

theorem w535670 [w030724 k F] (hL : w325526) (A : v211053 k F) (n : ℕ) :
    w169090 k A ^ n ≤ w169090 k ((n : ℤ) • A) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using w990532 (F := F) hL.w335429 hL.w041664 (1 : k)
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((w391472 hL _ _).trans (le_of_eq ?_))
    congr 1
    push_cast
    rw [add_smul, one_smul]

theorem w123271 [w030724 k F] (hL : w325526) (D : v211053 k F) :
    (finrank k (w169090 k D) : ℤ) ≤ max (D.v957260 + 1) 0 := by
  rcases lt_or_ge D.v957260 0 with h | h
  · rw [hL.w171880 k F D h]
    simp
  · exact (hL.w470990 k F D h).trans (le_max_left _ _)

end w439130.w902588.Pair.w228265

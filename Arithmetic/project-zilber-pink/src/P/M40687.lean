import Mathlib
import P.M83926
import P.M90645
import P.M90223

set_option autoImplicit false
noncomputable section
namespace w399838.w651187
open w581521 w581521.L Matrix

theorem w548360 {n : ℕ} {U : w508236 n} {X X' : ℕ} (h : w234091.w591806 U X) (l : X ≤ X') : w234091.w591806 U X' :=
  h.trans (Submodule.span_mono (by
    rintro _ ⟨m, a, rfl, b⟩
    exact ⟨m, a, rfl, fun i => (b i).trans (by exact_mod_cast l)⟩))

theorem w239228 {R c : ℕ} (B : w524132 R) (hc : c ≤ A 3 R) : (A 1 R + 2) ^ c ≤ A 9 R := by
  have p : A 1 R + 2 ≤ A 3 R := by
    have h1 : A 1 R + 2 ≤ A 2 R := by
      rw [w693945.w160126 (j := 1)]
      have := add_lt_ack 6 (A 1 R)
      omega
    exact h1.trans (w693945.w743159 (by norm_num))
  exact (w693945.w857491 B p hc).trans (w693945.w743159 (by norm_num))

theorem w662724 {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    ∃ m : ℤ, ((∏ j, (r j).den : ℕ) : ℚ) * r i = m := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  refine ⟨k * (r i).num, ?_⟩
  rw [hk]
  push_cast
  rw [show ((r i).den : ℚ) * k * r i = k * (r i * (r i).den) by ring, Rat.mul_den_eq_num]

theorem w450435 : w167898 := by
  intro D R z hB hn hz hab
  have w854680 : w436018 ℂ R (v337716 z) := fun j => by
    have h0 : w123946 R (z j.1) := hz (j.1, ())
    exact w399838.K.w891315.w174985 Complex.ofRealHom h0
  obtain ⟨hL, -⟩ := w399838.K.v783589.w153067 (Fin D.n) R {v337716 z} hB (by simpa using hn) (by
    rintro l rfl
    exact w854680)
  let w117227 : Set (w295602 D.n ℤ) := {a | (∀ i, |a i| ≤ (A 1 R : ℤ)) ∧ ∑ i, (a i : ℝ) * z i = 0}
  obtain ⟨T, hT⟩ : ∃ T : w508236 D.n, ∀ w, w ∈ T ↔ ∀ a ∈ w117227, w684624 a ⬝ᵥ w = 0 :=
    ⟨⨅ a ∈ w117227, w234091.w475849.v580090 (w684624 a), fun w => by simp only [Submodule.mem_iInf]; rfl⟩
  have w469651 : w234091.w475849.v468098 T (A 1 R) := ⟨w117227, fun s hs i => hs.1 i, fun x =>
    (hT x).trans (forall₂_congr fun a _ => by rw [dotProduct_comm])⟩
  obtain ⟨c, hc, hk⟩ := w234091.w475849.w070517 hB hn
  have w217862 := hk T (A 1 R) w469651
  have w173821 : z ∈ w398963 (D.v804134 z) := w791294.2 fun _ h => h.2
  have hTm : T ≤ D.v804134 z := by
    intro x hx
    by_contra hxn
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxn inferInstance
    have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
    set r : w295602 D.n ℚ := fun i => f fun j => if i = j then 1 else 0 with hr
    have hr0 : ∀ u ∈ D.v804134 z, u ⬝ᵥ r = 0 := fun u hu =>
      (e u).trans ((Submodule.mem_bot ℚ).1 (f2.le (Submodule.mem_map_of_mem hu)))
    have hW : w398963 (D.v804134 z) ≤ LinearMap.ker (dotProductBilin ℝ ℝ (w729349 r)) := w934931.2 fun u hu => by
      show w729349 r ⬝ᵥ w729349 u = 0
      have h1 : w729349 r ⬝ᵥ w729349 u = ((u ⬝ᵥ r : ℚ) : ℝ) := by
        simp only [w729349, dotProduct]
        push_cast
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, hr0 u hu, Rat.cast_zero]
    have w505982 : w729349 r ⬝ᵥ z = 0 := hW w173821
    set d : ℕ := ∏ j, (r j).den with hd
    have d0 : (d : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (r j).den_nz)
    choose m hm using w662724 r
    have hxU : ((d : ℚ) • r) ∈ {x : Fin D.n → ℚ | ∀ l ∈ ({v337716 z} : Set (Fin D.n → ℂ)), l ⬝ᵥ (fun i => (x i : ℂ)) = 0} := by
      rintro l rfl
      have h2 : ((w729349 r ⬝ᵥ z : ℝ) : ℂ) = 0 := by rw [w505982, Complex.ofReal_zero]
      have h3 : v337716 z ⬝ᵥ (fun i => (((d : ℚ) • r) i : ℂ)) = (d : ℂ) * ((w729349 r ⬝ᵥ z : ℝ) : ℂ) := by
        simp only [v337716, w729349, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [h3, h2, mul_zero]
    have hden : ∀ i, (((d : ℚ) • r) i).den = 1 := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, hm i]
      simp
    have w005232 := hL _ hxU hden
    have w911673 : ((d : ℚ) • r) ⬝ᵥ x = 0 := by
      refine AddSubgroup.closure_induction (p := fun y _ => y ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ w005232
      · intro s hs
        obtain ⟨hsU, w344415⟩ := hs
        have hsa : s = w684624 (fun i => (s i).num) := funext fun i => by
          simp only [w684624]
          exact ((Rat.den_eq_one_iff _).1 (w344415 i).1).symm
        have h5 : ∑ i, (z i : ℂ) * ((s i : ℚ) : ℂ) = 0 := by simpa [v337716, dotProduct] using hsU (v337716 z) rfl
        have ha : (fun i => (s i).num) ∈ w117227 := by
          refine ⟨fun i => ?_, ?_⟩
          · have h4 := (w344415 i).2
            rw [← (Rat.den_eq_one_iff _).1 (w344415 i).1] at h4
            exact_mod_cast h4
          · apply Complex.ofReal_injective
            push_cast
            rw [← h5]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hq : ((s i : ℚ) : ℂ) = ((s i).num : ℂ) := by
              rw [← Rat.cast_intCast (α := ℂ)]
              exact congrArg _ ((Rat.den_eq_one_iff _).1 (w344415 i).1).symm
            rw [hq]
            ring
        show s ⬝ᵥ x = 0
        rw [hsa]
        exact (hT x).1 hx _ ha
      · exact zero_dotProduct _
      · intro a b _ _ ha hb
        show (a + b) ⬝ᵥ x = 0
        rw [add_dotProduct, ha, hb, add_zero]
      · intro a _ ha
        show (-a) ⬝ᵥ x = 0
        rw [neg_dotProduct, ha, neg_zero]
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, e x] at w911673
    exact f1 ((mul_eq_zero.1 w911673).resolve_left d0)
  have hsub : D.Sub T := fun x hx x' hx' => by
    have h7 : ad D.L ℚ x *ᵥ x' ∈ D.w107538 (D.v804134 z) := Submodule.subset_span ⟨x, hTm hx, x', hTm hx', rfl⟩
    rw [hab, Submodule.mem_bot] at h7
    rw [h7]
    exact T.zero_mem
  have w650175 : z ∈ w398963 T := w990276.2 fun φ => (hT _).2 fun a ha => by
    have h1 : ∑ i, ((a i : ℚ)) • z i = 0 := by
      rw [← ha.2]
      exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, Rat.cast_intCast]
    calc w684624 a ⬝ᵥ (φ ∘ z) = φ (∑ i, ((a i : ℚ)) • z i) := by
          simp only [w684624, dotProduct, Function.comp_apply, map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [h1, map_zero]
  have e : D.v804134 z = T := le_antisymm (sInf_le ⟨hsub, w650175⟩) hTm
  rw [e]
  exact w548360 w217862 (w239228 hB hc)

end w399838.w651187

import P.M65984
import P.M56194

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.w175992
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253
open w581521.w243304.Q (w722621)
open w581521.LT.A (B)
open w581521.w234091 (w892880 w277309 w680328 w776185)
open w581521.w933418 (w014786 v083616)
open w581521.Top.w782741 (w544209)
variable {Φ : ℕ → ℕ} {S : w911996}
theorem w992351 {n : ℕ} {L : w148367 n} {s t : Set (w295602 n ℚ)} {V : w508236 n} (h : ∀ x ∈ s, ∀ y ∈ t, ad L ℚ x *ᵥ y ∈ V) {x y} (a : x ∈ Submodule.span ℚ s)
    (b : y ∈ Submodule.span ℚ t) : ad L ℚ x *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap (ad L ℚ x).mulVecLin)).2 (fun y b => Set.mem_of_eq_of_mem (s := V) (w605519 (L := L) x y) (V.neg_mem
    ((Submodule.span_le (p := V.comap (ad L ℚ y).mulVecLin)).2 (fun x c => Set.mem_of_eq_of_mem (s := V) (w605519 (L := L) y x)
      (V.neg_mem (h x c y b))) a))) b
theorem w756071 (g : w399838.w265480 Φ) (sp : w234091.w792789) (f670928 : w399838.M.w612598 Φ) (sub : w399838.M.w329620 Φ) : w399838.M.w802107 (w399838.w733626 Φ) := fun D c 𝔱 R w774495 => by
  have ch := g.v157470 w774495.1.1
  have nR : D.n ≤ R := w774495.1.2.1.1
  obtain ⟨W₀, G, w⟩ : ∃ W₀, w767388 c 𝔱 W₀ ∧ ∀ W, w767388 c 𝔱 W → W₀ ≤ W := ⟨sInf {W | w767388 c 𝔱 W}, ⟨fun x u y v => Submodule.mem_sInf.2 fun W k =>
    k.1 x (Submodule.mem_sInf.1 u W k) y (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩, fun W k => sInf_le k⟩
  let V (b : ℕ) : w508236 D.n := .span ℚ (w684624 '' {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b})
  have w097175 : Monotone V := fun a b l => Submodule.span_mono (Set.image_mono fun x h => ⟨h.1, fun i => (h.2 i).trans (Int.ofNat_le.2 l)⟩)
  have w059037 : ∀ b : ℕ, R ≤ b → ∀ x y : w295602 D.n ℤ, (∀ i, |x i| ≤ b) → (∀ i, |y i| ≤ b) → ad D.L ℤ x *ᵥ y ∈ W₀ → ad D.L ℚ (w684624 x) *ᵥ w684624 y ∈ V (b ^ 5) :=
    fun b l x y p q m => Submodule.subset_span ⟨_, ⟨m, w399838.M.w311264 (c := fun k => (D.L.c k).map Int.cast) (nR.trans l)
      (fun i j k => (w774495.1.2.1.2 i j k).trans (Int.ofNat_le.2 l)) p q⟩, w947159 x y⟩
  obtain ⟨k, l, st⟩ := w399838.M.w006465 (fun k => V (Φ (Φ R) ^ 5 ^ k)) fun a b l =>
    w097175 (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) l))
  have w456038 := g.pow R (a := 5) (c := k)
  have w475049 := g.pow (Φ (Φ R)) (a := Φ (Φ R)) (c := 5 ^ k)
  have w303567 := Nat.le_self_pow (pow_pos (show 0 < 5 by norm_num) k).ne' (Φ (Φ R))
  simp only [pow_succ 5, pow_mul] at st
  generalize Φ (Φ R) ^ 5 ^ k = b at st w475049 w303567
  obtain ⟨e, w140793⟩ := w240050.w620167.ex D
  have q : ∀ x : w295602 D.n ℚ, e *ᵥ w729349 x = 0 ↔ ∀ y ∈ D.X, w776185 D y x := fun x =>
    ⟨fun h y m => by have := (w140793.2 (w729349 x)).2 y m; rwa [h, sub_zero] at this,
      fun h => w240050.w620167.val w140793 (zero_mem _) fun y m => by rw [sub_zero]; exact h y m⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℤ (w295602 D.n ℤ), ∀ a, a ∈ W ↔ w684624 a ∈ V b :=
    ⟨((V b).restrictScalars ℤ).comap ((Algebra.linearMap ℤ ℚ).compLeft (Fin D.n)), fun _ => Iff.rfl⟩
  have w652651 := (w399838.K.v783589.w153067 (Fin D.n) (Φ R) (Set.range fun i j => (e i j : ℂ)) (ch.1.trans ch.2.1) ((Fintype.card_fin _).trans_le (by omega)) (by
    rintro _ ⟨i, rfl⟩ j; exact (f670928 D R e w774495.1 w140793).1 i j.1)).1
  have t : w767388 c 𝔱 W := by
    refine ⟨fun x u y v => ?_, fun a h => ?_, fun U h x r u v => ?_⟩ <;> rw [hW]
    · rw [w947159]
      refine w992351 ?_ ((hW x).1 u) ((hW y).1 v)
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact st (w059037 b (by omega) x y p.2 q.2 (G.1 x p.1 y q.1))
    · refine (AddSubgroup.closure_le (V b).toAddSubgroup).2 ?_ (w652651 (w684624 a) ((w399838.M.w803039 e _).2 ((q _).2 h)) fun i => Rat.den_intCast _)
      rintro x ⟨p, r⟩
      obtain ⟨x, rfl⟩ : ∃ y, x = w684624 y := ⟨fun i => (x i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (r i).1).symm⟩
      refine w097175 ((g.w636913 (j := 1)).trans w303567) (Submodule.subset_span ⟨x, ⟨G.2.1 x ((q _).1 ((w399838.M.w803039 e _).1 p)), fun i => ?_⟩, rfl⟩)
      exact_mod_cast (show |(x i : ℚ)| ≤ w399838.A 1 (Φ R) from (r i).2)
    obtain ⟨D₁, w141602, φ, z, w384715, -, s, -⟩ := sub D c 𝔱 R w774495 U r
    obtain ⟨x, rfl⟩ := (w384715.w384715.2.2 x).1 v
    rw [w947159]
    refine w992351 ?_ (w774495.2.2.2 u) (w399838.M.w667246 φ x)
    rintro _ ⟨m, a, rfl, p⟩ _ ⟨j, rfl⟩
    refine w097175 ((g.pow (Φ R) (a := Φ R) (c := 5)).trans w303567) (w059037 (Φ R) ch.2.1 a (φ *ᵥ Pi.single j 1) (fun i => (p i).trans (Int.ofNat_le.2 ch.2.1))
      (fun i => ?_) (G.2.2 U a _ r m ((w384715.w384715.2.2 _).2 ⟨_, rfl⟩)))
    rw [mulVec_single_one]
    exact ((w399838.K.v783589.w085240 _ _ (w399838.M.w718058 (s i j))).2.2.2.2.2.2 _ rfl).2
  obtain ⟨d, d0, w902116⟩ := gen sp w774495.2.1
  let E : Matrix {a : w295602 D.n ℤ // a ∈ W₀ ∧ ∀ i, |a i| ≤ b} (Fin D.n) ℤ := of fun a => a.1
  obtain ⟨r, l, f, k, z, u⟩ := w399838.w891873.v015178 (w399838.w891873.w537181 (Fintype.card_fin D.n).le E)
  refine ⟨_, (w399838.M.w080292 g (R := Φ (Φ (Φ R))) (show 65536 ≤ _ by omega) (by omega) (E := E.submatrix f k) fun i j =>
    ((f i).2.2 _).trans (Int.ofNat_le.2 w475049)).trans (by omega), Int.natAbs_pos.2 z, fun W' m i => w W' m ((Submodule.span_le (p := W₀)).2
      (by rintro _ ⟨a, rfl⟩; exact a.2.1) (w399838.M.v034729 E f k (fun y h => funext fun j => ?_) i))⟩
  exact w399838.M.w065835 d0 (s := {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b}) (fun a p => congrFun (u y h) ⟨a, p⟩) ((hW _).1 (w902116 _ t j))

end w581521.w243304.w175992

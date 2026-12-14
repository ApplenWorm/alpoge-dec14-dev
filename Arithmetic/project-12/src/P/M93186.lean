module
public import P.M59303
import P.M37204
import P.M14174

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} (ι : ℕ ↪ ℕ)

abbrev w357546 (a : w617383 p m) : w131897 → ZMod (p ^ (m + 1)) := v489398 _ ι a
def w475897 (N : w943200 p m) : w131897 → N → ZMod (p ^ (m + 1)) := fun ω a => w357546 ι a.1 ω

private def w371438 (ω : w131897) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := w357546 ι a ω
  map_add' a b := congrFun (w964112 ι a b) ω
  map_smul' c a := congrFun (w246463 ι c a) ω

private def w596710 {d : ℕ} (x : Fin d → ZMod (p ^ (m + 1))) : w617383 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
  ∑ l : Fin d, x l • Finsupp.lapply (l : ℕ)

private def w549664 (N : w943200 p m) (d : ℕ) : (Fin d → ZMod (p ^ (m + 1))) →+ N → ZMod (p ^ (m + 1)) :=
  .mk' (fun x a => w596710 x a.1) fun x y => funext fun a => by simp [w596710, add_mul, Finset.sum_add_distrib]

variable {ι} [Fact p.Prime] {N N' : w943200 p m} {g : w234091 p m} {d : ℕ} {j : Fin d → ℕ}

private theorem w176721 : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)

private theorem w044885 {ω ω' : w131897} : w475897 ι N ω = w475897 ι N ω' ↔ N ≤ (w371438 ι ω).eqLocus (w371438 ι ω') :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a.2⟩

private theorem w485529 (ψ : w617383 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1))) {a : w617383 p m} (ha : a ∈ low p m d) :
    w596710 (fun l : Fin d => ψ (v663444 l)) a = ψ a := by
  rw [low, Finsupp.supported_eq_span_single] at ha
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l' : Fin d, (l' : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  simp [w596710, Finsupp.single_apply, Fin.val_inj]

private theorem w875202 {x : Fin d → ZMod (p ^ (m + 1))} : x ∈ (w549664 N d).ker ↔ ∀ a ∈ N, w596710 x a = 0 :=
  ⟨fun h a ha => congrFun h ⟨a, ha⟩, fun h => funext fun a => h a a.2⟩

private theorem w392912 (h : N ≤ low p m d) :
    w475897 ι N = w549664 N d ∘ fun ω (l : Fin d) => v724479 (p ^ (m + 1)) (ι l) ω := by
  funext ω a
  simp only [← w037283]
  exact (w485529 (w371438 ι ω) (h a.2)).symm

private theorem w422567 (h : N ≤ low p m d) (h' : N' ≤ low p m d) :
    (w549664 (N ⊓ N') d).ker = (w549664 N d).ker ⊔ (w549664 N' d).ker := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨ψ, w422237, w990197⟩ := v353820.w261796 (w596710 x) (w875202.1 hx)
    refine AddSubgroup.mem_sup.2 ⟨x - fun l : Fin d => ψ (v663444 l), ?_, fun l => ψ (v663444 l), ?_, sub_add_cancel _ _⟩
    · exact (w549664 N d).sub_mem_ker_iff.2 (funext fun a => ((w485529 ψ (h a.2)).trans (w422237 a a.2)).symm)
    · exact w875202.2 fun a ha => (w485529 ψ (h' ha)).trans (w990197 a ha)
  · exact w875202.2 fun a ha => w875202.1 hx a ha.1
  · exact w875202.2 fun a ha => w875202.1 hx a ha.2

private theorem w724606 {i : ℕ} (hi : i ≤ m + 1) (x y : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x = (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * y ↔
      v040221 p i x = v040221 p i y := by
  have split : p ^ (m + 1) = p ^ (m + 1 - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have cast : ∀ z : ZMod (p ^ (m + 1)),
      (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * z = (p ^ (m + 1 - i) * z.val : ℕ) := fun z => by simp
  rw [cast, cast, v040221, v040221, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  nth_rw 1 [split]
  exact Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

private theorem w804081 (hj : ∀ l, j l ≤ m + 1) {ω ω' : w131897} : w475897 ι (v930599 g j) ω = w475897 ι (v930599 g j) ω' ↔
    ∀ l, v040221 p (j l) (w357546 ι (w080701.v099498 g l) ω) = v040221 p (j l) (w357546 ι (w080701.v099498 g l) ω') := by
  rw [w044885, v930599, iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [v642264, Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, LinearMap.map_smul, LinearMap.map_smul]
  exact w724606 (hj l) _ _

theorem w536483 (g : w234091 p m) (d : ℕ) : w369767 fun ω (l : Fin d) => w357546 ι (w080701.v099498 g l) ω := by
  convert (w750216 (w176721 (p := p) (m := m)) (Fin.valEmbedding.trans ι)).w205776 (w687699 _ ι g) using 1
  funext ω l
  rw [w357546, w080701.v099498, ← w257700 ι w176721, w037283]
  rfl
theorem w308142 {a : w617383 p m} (h : w820074 a) : w369767 (w357546 ι a) := by
  obtain ⟨g, rfl⟩ := h
  exact (w834876.1 (w536483 g 1)).1 0
theorem w673890 (h : N ≤ low p m d) : DependsOn (w475897 ι N) (w490805 (p ^ (m + 1)) ι d : Set v642603) :=
  fun _ _ agree => funext fun a => w968086 ι (fun _ hl => Finset.mem_range.2 (h a.2 hl)) agree
theorem w293240 (h : N ≤ N') : w704569 (w475897 ι N) (w475897 ι N') :=
  fun _ _ e => w044885.2 (h.trans (w044885.1 e))
theorem w383882 (hj : ∀ l, j l ≤ m + 1) :
    w704569 (w475897 ι (v930599 g j)) (fun ω (l : Fin d) => v040221 p (j l) (w357546 ι (w080701.v099498 g l) ω)) ∧
    w704569 (fun ω (l : Fin d) => v040221 p (j l) (w357546 ι (w080701.v099498 g l) ω)) (w475897 ι (v930599 g j)) :=
  ⟨fun _ _ e => (w804081 hj).2 (congrFun e), fun _ _ e => funext ((w804081 hj).1 e)⟩
theorem w503182 (g : w234091 p m) (a : w617383 p m) : w205776 (w687699 _ ι g) (w357546 ι a) = w357546 ι (g.1 a) := w257700 ι w176721 g a
theorem w718929 (h : N.FG) (h' : N'.FG) : w917932 (w475897 ι N) (w475897 ι N') (w475897 ι (N ⊓ N')) := by
  obtain ⟨d, hd⟩ := w049001.1 (h.sup h')
  obtain ⟨w460537, w738821⟩ := sup_le_iff.1 hd
  rw [w392912 w460537, w392912 w738821, w392912 (inf_le_left.trans w460537)]
  exact v353820.w286799 (w750216 w176721 (Fin.valEmbedding.trans ι)) _ _ _ (w422567 w460537 w738821)

end w357961.w560388

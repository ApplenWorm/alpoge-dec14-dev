import P.M30714
import P.M42059
import P.M82240
import P.M81393
import P.M71465
import P.M93961
import P.M80335

namespace w439130.w611278

open w960567 in
private theorem w118028 {r r' : ℕ} (h : r ≤ r') (x : ℕ) : w945811 r x ≤ w945811 r' x :=
  ack_mono_left (x + 5) h

open w960567 in
theorem w294402 (hD : w121123) (hR : w766873)
    (hP : w643456) :
    (w348852 fun g n d => ack 40 (g + n + d + 5)) ∧ w647700 ∧
      w568448 := by
  have hN := w728344
  have w980278 := (w595962.w957820).2.2 5 le_rfl
  have w270285 : ∀ g, 4 * w595962.w493923 g ≤ w945811 4 g := hN.2.2.2.1
  have w162880 : ∀ g, w595962.w543411 g ≤ w945811 10 g := fun g =>
    (w270285 g).trans (w118028 (by norm_num) g)
  refine ⟨w389688 w616699 (r := 25)
    w439130.w276051.w524217.w849657
    (w966755 w595962.w957820.1.1 w595962.w957820.1.2.1
      (B := w074033) w073050
      w730355
      (w010908 w688424 w949397.w556755)
      w595962.w957820.1.2.2)
    w050526 w891947 (fun _ _ hM hd => w023044 hM hd)
    w595962.w017300 w595962.w003471
    w595962.w055640 w595962.w151247 (by norm_num)
    (fun g n => w361020.w278899 (by norm_num) g n)
    (fun g n M d => w361020.w118484 (by norm_num) g n M d)
    (fun g => hN.2.2.2.2.2 10 _ _ _ _ (by norm_num) hD hR w162880 g)
    (fun g => (w270285 g).trans (w118028 (by norm_num) g))
    (fun g => (hR g).trans (w118028 (by norm_num) g))
    (fun g M => (w980278.2.2.2 g M).trans (ack_mono_left _ (by norm_num)))
    (fun g M => (hP g M).trans (w118028 (by norm_num) _))
    (fun g M => (hN.2.2.2.2.1 g M).trans ?_), w909021, w260145⟩
  gcongr
  exact_mod_cast w118028 (by norm_num) _

theorem w006066 :
    (w960567.w348852 fun g n d => ack 40 (g + n + d + 5)) ∧ w647700 ∧
      w568448 :=
  w294402 w287805 w602975 w388133

end w439130.w611278

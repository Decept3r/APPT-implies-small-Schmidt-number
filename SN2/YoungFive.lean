import SN2.YoungFinite
namespace SN2.YoungFinite
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
theorem young_mass_five : collect (sh5.flatMap terms) = [(0,120)] := by decide +kernel
end SN2.YoungFinite
